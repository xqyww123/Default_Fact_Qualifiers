# default_fact_qualifiers 计划

rev 6（2026-11-11，第三轮评审后；judge 裁定改完这一版可直接进入实现）。标记：【已定】是用户已经明确决定的；【提案】是我提出、
还没有得到用户批准的，不能当作基线。

## 1. 这个 feature 是什么

一句话：**一个 proof context 可以带一串 qualifier；在这个 context 里写一个 fact 的名字 `x`
时，Isabelle 会依次试 `q1.x`、`q2.x`、…，第一个存在的就是结果，好像用户亲手写了 `qi.x`。**
这串 qualifier 叫这个 context 的 default fact qualifiers。

它只改"名字怎样解析成 fact"这一步。它不复制 fact，不新建名字，不改 fact 的内容。

### 1.1 为什么需要它（背景）

concept 是 unary 的 light locale（计划在 MLML 的 `ai-artifacts/CONCEPT_UNARY_PLAN.md`）。那份
计划 2.3 节已定：concept 体内证出的 fact 一律按全局形式存，例如 `group` 这个 concept 体内的
`assoc` 存成全局 fact `group.assoc : group ?S ⟹ …`，不再像 stock locale 那样在 context 里另存
一份局部 fact。于是有两处写不出短名字：

1. 祖先的 fact。`group` 继承 `monoid`，在 `group` 的 context 里想用 `monoid.assoc`，必须写全名。
2. 重新打开的 context。`context group begin … end` 里想用 `group.assoc`，也必须写全名
   （今天的 light_locale 包就是这样，README 里的写法是 `LF.foo[OF LF_axioms]`）。

有了 default fact qualifiers，concept target 在打开 context 时把
`["Group.group", "Group.monoid", …]` 这串 qualifier 放进去，`assoc` 就先解析成 `group.assoc`，
没有再试 `monoid.assoc`。零份拷贝。

### 1.2 范围

【已定】（用户 2026-11-10：单独开一个 feature repository，放在 `sledgehammer_fact_trigger`
之后、`light_locale` 之前，名字 `default_fact_qualifiers`）

- 本 feature 只做 Pure 里的通用机制：存放这串 qualifier 的地方，加上解析规则。
- 2026-12-12 起，bundle、attribute、method 的名字也照同一条规则读。那一部分的设计、代码与测试在
  `BUNDLE_ATTRIBUTE_METHOD_NAMES_PLAN.md`；本文件只讲 fact。规则的函数体随之挪进两处共用的
  `resolve_default_qualifiers`（那份文件 4.1），下面 3.2 节的 `resolve_default_fact_qualifiers` 现在只调它。
- concept target 怎样算出这串 qualifier、在哪一刻放进去，属于 light_locale，不在本计划内。
  本 feature 不依赖 concept，也不依赖 `sledgehammer_fact_trigger` 的代码；它在分支链上排在
  `sledgehammer_fact_trigger` 之后只是位置安排。

## 2. 解析规则

设 proof context `ctxt` 的 default fact qualifiers 是 `[q1, …, qn]`，用户写了名字 `x`
（`x` 可以带点，例如 `add.x`）。下面"stock 解析"指打补丁前 Isabelle 对一个名字做的事：
先在 context 的 fact 表里查，查不到再到 theory 的 fact 表里查
（`src/Pure/Isar/proof_context.ML:1044-1047` 的 `retrieve_generic`）。

规则共三步，取第一个成立的：

1. 【已定】（用户 2026-11-10："赞同前者赢"）**proof context 自己的 fact 优先。** 如果 stock 解析把 `x` 解析成一个内部名字以
   `local.` 开头的 fact（Isar 证明里 `assume`、`have`、`note`、`obtain`、`case` 绑定的 fact，
   以及 `this`、`assms`、`that` 都是这种），结果就是它。context 自己起的别名也算它自己的：`local.x` 与 `x`
   指同一个 fact 时（块里 `named_theorems` 声明的、Eisbach 方法的 `uses` 参数），结果也是它
   【用户 2026-12-12 08:55:38 UTC「同意」；理由在 `BUNDLE_ATTRIBUTE_METHOD_NAMES_PLAN.md` 第 2 节】。
2. 【已定】**依次试 qualifier。** 对 i = 1…n，把 `qi` 和 `x` 用点接起来得到名字 `qi.x`；
   如果 stock 解析能把 `qi.x` 解析成一个存在的 fact，那么这次引用的行为与用户亲手写 `qi.x`
   完全相同，到此为止。这句承诺只管"在带 qualifier 的那个 proof context 里解析名字时"
   （用户 2026-11-10 定）；同一段源文本若在背景 theory 上被再解析一次，那里没有 qualifier
   （2.4 节）。
   `qi.x` 不是名字时，再按从长到短试 `qi` 每个更短的后缀 `s`：`s.x` 读到的 fact 的全名在 `qi`
   之下，就取 `s.x`。原因：qualifier 是带 theory 名的完整前缀，而保留 theory 名的名字都不能丢掉
   一个非强制的 name component 又保留其后另一个非强制的；所以 `T.Q.R.A.G.foo`（`R`、`G` 非强制）叫
   `Q.A.G.foo`，不叫 `T.Q.A.G.foo`。在 concept 树上先做（`Isabelle2026/concept` 6c4e600，zone E
   报的）；【用户 2026-12-17「可以，去做吧」：搬到本 feature 的分支】。
3. 【已定】**否则按 stock 解析 `x`。** 包括查不到时的报错文本和补全建议，一字不变。

`n = 0`（没有设 qualifier）时走的就是 stock 的代码路径，行为与打补丁前相同。

### 2.1 例子

context 的 default fact qualifiers 是 `["Group.group", "Group.monoid"]`，全局有 fact
`Group.group.inv_closed`、`Group.monoid.assoc`、`Group.monoid.one_closed`、`HOL.refl`，
另有 `Group.group.one_closed`。

| 用户写 | 结果 | 走的是哪一步 |
|---|---|---|
| `inv_closed` | `Group.group.inv_closed` | 第 2 步，i = 1 |
| `assoc` | `Group.monoid.assoc` | 第 2 步，i = 1 不存在，i = 2 存在 |
| `one_closed` | `Group.group.one_closed` | 第 2 步，i = 1 先命中，排在前面的 qualifier 赢 |
| `monoid.one_closed` | `Group.monoid.one_closed` | 第 2 步都不存在（`Group.group.monoid.one_closed` 等），第 3 步 |
| `refl` | `HOL.refl` | 第 3 步 |
| 证明里先 `have assoc: …` 再写 `assoc` | 那个 `have` 的 fact | 第 1 步 |
| `assoc(1)`、`assoc[of a]` | 先按上面解析名字，再做选择、套 attribute | 选择和 attribute 不受影响 |
| `nosuch` | 报错 `Undefined fact: "nosuch"`，与 stock 相同 | 第 3 步 |

### 2.2 每一步为什么这样定

- **第 1 步在前的理由。** `this`、`assms`、`that`、`Suc.IH` 这些名字都是 proof context 自己的
  fact。如果 qualifier 先于它们，那么某个 concept 里恰好有一条叫 `that` 的 lemma，就会让
  这个 concept 的 context 里所有 `obtain` 之后的 `that` 悄悄指向别的东西。stock locale 也是
  后绑定的局部名字遮住先前的。
- **第 2 步说"好像用户亲手写了 `qi.x`"的理由。** 这样本 feature 不需要自己定义任何查找语义：
  名字的部分限定、隐藏名字、动态 fact、PIDE 的 entity markup（鼠标悬停、跳转到定义）都由
  stock 对 `qi.x` 的处理给出。concept target 放进去的是完整的内部名字前缀
  （`Group.group`），所以 `qi.x` 不会有歧义。第 2 步的后缀 `s.x` 去掉了 theory 名，别的 theory
  可能存着同一个名字：读到哪条由 name space 定，读到的不在 `qi` 之下就不取（6c4e600 的评审接受了这一点）。
- **第一个命中的赢、不报歧义、不警告**【已定】（用户 2026-11-10：赞同"排在前面的赢、不报错"）。
  理由：qualifier 的顺序由放它的一方决定（concept 放的顺序是自己、major 链上的祖先、…），
  顺序本身就是优先级。`group.one_closed` 遮住 `monoid.one_closed` 是想要的行为；想要被遮住的
  那条，写 `monoid.one_closed`。报错的做法会让祖先新增一条同名 lemma 波及所有后代。哪些
  qualifier 放进列表、按什么顺序（例如两个互不相干的 parent 下有重名时放不放），是放它的
  一方的责任，不在本 feature 内。
- **qualifier 遮住同名全局 fact 的理由。** 与 stock locale 相同：locale context 里的 `foo`
  遮住全局的 `foo`，要全局那条就写带 theory 名的全名。打印也与 stock locale 相同：被遮住的
  全局 fact 打印成长名字（2.3 节）。

### 2.3 打印：两个 `Proof_Context` 打印函数打印出的名字读回同一个 fact

【已定】（用户 2026-11-10 采纳评审意见 1）

问题：stock 打印 fact 名字用 `Name_Space.extern`，它只在"这个短名字在 name space 里读回来
还是同一个 fact"时才用短名字。qualifier 不在 name space 里，`extern` 看不到它。设 qualifier 是
`Group.group`，`Group.group.refl` 存在；不加处理的话 `HOL.refl` 仍打印成 `refl`，而 `refl`
按第 2 步读成 `Group.group.refl`。stock locale 没有这个问题，因为遮住全局 fact 的局部 fact 与
它在同一张表里。

**唯一的检验**【已定】（用户 2026-11-11 采纳第三轮评审的统一）：一个写法 `x` "读得回"，是指在
这个 context 里按第 2 节的规则解析 `x`，得到的正是要打印的这条 fact（内部名字 `name`）。
打印函数用到的每个候选写法都过这同一个检验；承诺和实现是同一句话。

打印 `name` 的步骤（设了 qualifier 时；没设时直接调 stock 的 `Name_Space.extern`，输出与
stock 逐字相同）：

1. **stock 的候选。** stock 从短到长列出 `name` 的候选写法（`name_space.ML:312-322`），取第一个
   读得回的。做法照 stock 对常量的先例（`proof_context.ML:389-391, 410` 的
   `extern_const = Name_Space.extern_if (printable_const ctxt)`），把"读得回"作为谓词传给
   `Name_Space.extern_if`。
2. **缩短**【已定】（用户 2026-11-10："打印缩短可以现在做"）。对每个使 `name` 以 `qi.` 开头的
   qualifier `qi`，去掉 `qi.` 剩下的部分 `y`（非空，可以带点，如 `add.x`）若读得回，就是一个
   缩短候选。
3. 有缩短候选、且其中段数最少的比第 1 步的结果段数**严格更少**时，打印它；否则打印第 1 步的
   结果（段数相同时用 stock 的）。

只在默认打印模式下这样做：`names_long`、`names_short` 打开时保持 stock 的含义，不缩短。

三个特殊名字 `""`、`"_"`、`"nothing"` 永远不算读得回：Isabelle 把它们直接读成固定的东西
（空名、`asm_rl`、空 fact 列表，`proof_context.ML:1076-1079`），不查任何名字。所以
`T.Q1.nothing` 不会缩短成 `nothing`。这里的承诺只和 stock 一样强：theory 级的 `T.nothing` 在
stock 里就打印成 `nothing` 而读不回。无名的 fact（内部名字是 `""`）照 stock 原样处理。

例子，qualifier 是
`["Group.group", "Group.monoid"]`：

| fact | 打印 | 原因 |
|---|---|---|
| `Group.group.inv_closed` | `inv_closed` | `inv_closed` 读回它自己 |
| `Group.monoid.assoc` | `assoc` | `group` 名下没有 `assoc`，读回它自己 |
| `Group.group.one_closed` | `one_closed` | 排在前面的 qualifier 命中 |
| `Group.monoid.one_closed` | `monoid.one_closed` | `one_closed` 读回的是 `group` 那条，候选作废 |
| `Group.group.assoc2`，而证明里有 `have assoc2: …` | `group.assoc2` | `assoc2` 读回的是局部那条，候选作废 |
| `HOL.refl`，而 `Group.group.refl` 存在 | `HOL.refl` | `refl` 读回的是 `group` 那条，stock 的候选 `refl` 作废 |

这条承诺的范围：默认打印模式下的两个打印函数 `Proof_Context.markup_extern_fact`（`:477-485`）
和 `Proof_Context.pretty_thm_name`（`:487-488`），以及经过它们的 `pretty_fact`
（`print_theorems`、结果显示）、`Simplifier_Trace`（`simplifier_trace.ML:233, 322`）、metis 的
"Unused theorems" 警告（`metis_tactic.ML:232`）、`find_unused_assms`。打开 `names_short` 时
`extern_if` 直接返回最短名字、不问谓词（`name_space.ML:332-333`），那种模式下 stock 本来也
不保证读回；`names_long` 打印完整名字，总能读回。

不归本 feature 管、保持 stock 的，它们仍可能打印出一个会被 qualifier 改道的短名字：

- 直接调用 `Facts.extern` / `Name_Space.extern` 的代码（`Facts.extern` 在 `proof_context.ML`
  之前加载，没法知道 qualifier）。其中 Sledgehammer 自己有读回比对
  （`sledgehammer_fact.ML:496-523` 的 `check_thms`，比对不上就退到完整名字），不会输出错名字。
- 经 `Global_Theory.print_thm_name` 打印的：老式 `simp_trace` 的消息
  （`raw_simplifier.ML:475-479`）、metis 的 name hint 回退（`metis_tactic.ML:328`）。
  `Global_Theory` 的打印函数只看 theory 的表，stock 里就不管 context 的 fact。

### 2.4 承诺的边界：背景 theory 上的再解析

【已定】（用户 2026-11-10："把承诺说窄就好了"）

stock 的 theory target 存一条 lemma 时存两份：context 里一份局部的，背景 theory 里一份全局的。
全局那份是把 lemma 语句上的 attribute 的源文本交给 `Attrib.global_notes`，在 theory 上重新
解析（`generic_target.ML:407-408` 的 `theory_target_notes`）。theory 没有 qualifier。

例子：一个 theory 级的 `context begin … end` 带 qualifier `T.Q1`，全局有 `T.Q1.foo`。
`lemma bar [OF foo]: …` 的局部那份解析成功，全局那份在 theory 上解析 `foo` 时报
`Undefined fact: "foo"`；写 `[OF Q1.foo]` 则两份都成功。证明正文里的引用
（`by (rule foo)`、`using foo`）只解析一遍，不受影响。

本 feature 不改这一点（否则要在 theory 上也存 qualifier，或改 stock theory target 存 fact 的
方式）。它是放 qualifier 的 target 的义务，写进 README：这样的 target 往 theory 里存全局 fact
之前，必须先在带 qualifier 的 context 里把每条 fact 的 attribute 求值一次
（`Attrib.partial_evaluation lthy`），求值后 attribute 里是 thm 而不是名字。light_locale 的
`concept_notes` 已经这样做（它的私有树 `generic_target.ML:440-466`；评审的 judge 读源码核实，
未运行）。

### 2.5 不做的事

【已定】（用户 2026-11-10："补全我们不用管"、"不需要 Isar 语法"）以下两件本 feature 不做：

1. **补全不变。** 写了一半的 `ass` 不会被补全成 `assoc`（会像 stock 一样补全成
   `group.assoc`、`monoid.assoc`）。遗留：查找失败后的补全仍可能为 `HOL.refl` 建议 `refl`，
   即使 `refl` 在这个 context 里读成别的 fact。
2. **没有 Isar 语法。** 只有 ML 接口。放 qualifier 的是 target 的实现者（concept），不是
   写 theory 的用户。

## 3. 实现

只改一个文件：`src/Pure/Isar/proof_context.ML`。

### 3.1 存放

【已定】（用户 2026-11-10：认可列表这个形状，批准下面三个名字）一个 `Proof_Data`，类型
`string list`，初值 `[]`。列表的每个元素是一个完整的 qualifier；每次引用只拿其中一个去接
名字，从不把两个 qualifier 拼在一起。它是 proof context 的数据，所以
嵌套的 context（`proof … qed`、`context begin … end`、`{ … }`）自动继承，不随 theory 合并。

`PROOF_CONTEXT` signature 新增三项：

    val default_fact_qualifiers: Proof.context -> string list
    val put_default_fact_qualifiers: string list -> Proof.context -> Proof.context
    val resolve_default_fact_qualifiers: Proof.context -> xstring -> xstring

`put` 是纯函数，返回的 context 的 qualifier 整串换成给的那串；它只作用于返回的 context 和
之后从它派生的 context，不作用于 theory。没有"追加"的接口：嵌套时要在外层基础上加，自己先读
再 `put`，因为谁排前面只有放它的一方能定。

第三项就是 3.2 节的那个函数：给一个用户写的名字，返回规则选中的
名字（`x` 本身、某个 `qi.x`，或某个 `s.x`（2 节第 2 步））。`retrieve_generic`、2.3 的打印谓词、外部工具三方共用这一份，
规则只有一个实现。README 写明：自己用 `Facts.intern` 解析 fact 名字的代码，要先把名字过一遍
这个函数。本计划之外的后续工作（MLML）：Isa-Mini 的 `agent_server.ML:958, :1029`、
`library/proof.ML:1936` 改用它；Isa-Mini `agent_server.ML:963, :1601` 与
`PlainAgent/plain_agent_app.ML:344` 的 `Facts.extern` 改用 `Proof_Context.markup_extern_fact`。

`put` 整串替换。qualifier 是长名字前缀，原样保存，放进去时不检查（一个名下没有任何 fact 的
qualifier 只是每次都不命中）。

放 qualifier 的一方要注意（写进 README）：`Local_Theory.reset`
（`local_theory.ML:167`）会回到 local theory 保存的 target context，所以 qualifier 必须放在
target context 上（target 的 init，或 `Local_Theory.map_contexts`），不能只放在某条命令手里的
那个 context 上。

### 3.2 解析

全仓库里把名字解析成 fact 的入口（扫描命令：
`/usr/bin/grep -rnI "Facts\.retrieve\|Facts\.check \|retrieve_generic\|get_fact_generic" --include='*.ML' src`）：

| 位置 | 是什么 | 本 feature |
|---|---|---|
| `proof_context.ML:1044` `retrieve_generic`（`Context.Proof` 分支） | `get_fact`、`get_thms`、`get_fact_generic` 的唯一入口；Isar 的 fact 引用（`attrib.ML:287`）、`@{thm …}`（`ml_thms.ML:75`，经 `attrib.ML:287`）、`@{lemma …}` 的 `by` 部分（`ml_thms.ML:101`）、`named_theorems.ML:81` 都经过它 | **改这里** |
| `proof_context.ML:1047` `retrieve_generic`（`Context.Theory` 分支） | theory 上的解析 | 不改（theory 没有 qualifier） |
| `global_theory.ML:78, 174` | `Global_Theory.check_fact`、`get_thms` | 不改 |
| `bnf_gfp_grec_sugar_tactics.ML:121` | BNF 内部按固定名字取 fact | 不改 |

改法：`retrieve_generic` 的 `Context.Proof` 分支在调用 stock 逻辑之前先决定用哪个名字。

    (*the three names that retrieve reads without any lookup*)
    fun special_fact "" = SOME [Drule.dummy_thm]
      | special_fact "_" = SOME [Drule.asm_rl]
      | special_fact "nothing" = SOME []
      | special_fact _ = NONE;

    (*the internal name that stock resolution finds for xname: context table first, then theory table*)
    fun find_fact ctxt xname =
      let
        fun find facts =
          let val name = Facts.intern facts xname
          in if Facts.defined facts name then SOME name else NONE end;
      in
        (case find (facts_of ctxt) of
          NONE => find (Global_Theory.facts_of (theory_of ctxt))
        | some => some)
      end;

    fun resolve_default_fact_qualifiers ctxt xname =
      (case default_fact_qualifiers ctxt of
        [] => xname
      | qualifiers =>
          if is_some (special_fact xname) orelse
            (case find_fact ctxt xname of SOME name => is_some (Long_Name.dest_local name) | NONE => false)
          then xname
          else
            (case find_first (is_some o find_fact ctxt) (map (fn q => Long_Name.append q xname) qualifiers) of
              SOME xname' => xname'
            | NONE => xname));

`special_fact` 把 stock `retrieve` 里那三行 `case`（`:1076-1079`）提成一张表，`retrieve` 改成
用它（行为不变），`resolve` 对这三个名字原样返回；两边共用一张表，不可能不一致。`Drule` 在
`proof_context.ML` 之前加载（`ROOT.ML:195` 对 `:237`）。`find_fact` 是局部函数，不导出。

然后 `retrieve_generic (Context.Proof ctxt) (xname, pos)` 用
`(resolve_default_fact_qualifiers ctxt xname, pos)` 调用原来的两行。

打印（2.3 节）：以上几个函数和 `Proof_Data` 放在 "hybrid facts" 那组打印函数之前（`:477`
之前）。一个局部辅助函数算外部名字，`markup_extern_fact` 和 `pretty_thm_name` 都调它；两个
函数各自保留 stock 原有的 markup（前者含动态 fact 的 markup，后者是 `Name_Space.markups` 加
`Thm_Name.print_suffix`）和 stock 对无名 fact `""` 的处理（`:477`、`thm_name.ML:103`），所以
markup 与 stock 没有差别。辅助函数：

    fun extern_fact ctxt facts name =
      let
        val space = Facts.space_of facts;
        val qualifiers = default_fact_qualifiers ctxt;
      in
        if null qualifiers then Name_Space.extern ctxt space name
        else
          let
            fun reads_back x =
              is_none (special_fact x) andalso
              find_fact ctxt (resolve_default_fact_qualifiers ctxt x) = SOME name;
            val stock = Name_Space.extern_if reads_back ctxt space name;
            val shortened =
              if Config.get ctxt Name_Space.names_long orelse Config.get ctxt Name_Space.names_short
              then []
              else
                qualifiers
                |> map_filter (fn q => try (unprefix (q ^ Long_Name.separator)) name)
                |> filter reads_back
                |> sort (int_ord o apply2 Long_Name.count);
          in
            (case shortened of
              y :: _ => if Long_Name.count y < Long_Name.count stock then y else stock
            | [] => stock)
          end
      end;

- 用哪张表（用户 2026-11-11 采纳代码评审意见 1）：表由调用方查一次、作为参数 `facts` 传入。
  `markup_extern_fact` 保持 stock 的函数体，只把其中 `Facts.markups_extern ctxt facts name` 那
  一行换成 `markups_extern_fact ctxt facts name`（它是
  `(Name_Space.markups (Facts.space_of facts) name, extern_fact ctxt facts name)`）；
  `pretty_thm_name` 查一次表、判一次 `""`，与 `Thm_Name.print_prefix` 同形。两处传入的都是
  `facts_of_fact ctxt name`（`:468-475`），就是 stock 打印函数用的那张（`:480, :488`）。
  用 `facts_of ctxt` 是错的：theory 在 context 建立之后新增的 fact 只在 theory 的表里
  （concept 体内新证的 fact 都是这种），会打印成 `??.…`。
- `reads_back` 是 2.3 节那一个检验，stock 的候选和缩短的候选都用它，全文件只此一处。
- `unprefix (q ^ ".")` 保证剩下的部分非空：fact 的全名恰好等于某个 qualifier 时（HOL 里有一条
  lemma 就叫 `group`）不产生空候选。
- qualifier 为空时走 `Name_Space.extern`，输出与 stock 相同是由代码结构保证的。

要点：

- **先决定名字，再调用一次 stock 的 retrieve。** `Facts.intern` 和 `Facts.defined` 不发 PIDE
  报告；`Facts.retrieve` 才发（`facts.ML:164-170` 的 `check`）。所以 `pos` 上只会有一条
  entity markup，指向最终选中的 fact。不能用"先 retrieve `x`，失败或不满意再 retrieve `qi.x`"
  的写法，那样会在同一位置留下两条指向不同 fact 的 markup。
- **`find_fact` 查两张表的理由。** proof context 的 fact 表初值是创建时 theory 的 fact 表
  （`proof_context.ML:268-278`），theory 之后新增的 fact 不在里面，stock 靠回退到 theory 的表
  找到它们（`:1045-1046`）。`find_fact` 与 stock 的这两步对应。
- 隐藏的名字：`Facts.intern` 对隐藏名字返回 `??.` 开头的名字，`Facts.defined` 为假，所以不命中。
- `""`、`"_"`、`"nothing"` 三个特殊名字由 `special_fact` 处理（见上），在 `retrieve` 里到不了
  `retrieve_generic`，在 `resolve` 里原样返回。字面 fact（`‹prop›`，`Facts.Fact`）不经过名字
  解析，不受影响。
- `proof_context.ML` 在 Pure 的引导阶段加载，不能用 `\<^here>`、`@{make_string}` 以外的
  antiquotation；上面的代码没有用。

### 3.3 性能

没有设 qualifier 的 context：多一次 `Proof_Data` 读取和一次空表判断。设了 n 个 qualifier 的
context：每次名字引用多至多 1 + 2n 次 name space 查找（`Symtab`/`Change_Table` 查找），不解析
term，不碰 thm；`qi.x` 不是名字时，每个 `qi` 另按它的 name component 数多几次查找（2 节第 2 步）。

## 4. 测试

测试 session `Default_Fact_Qualifiers_Test`（`tests/ROOT`，父 session `HOL`），一个 theory。
不依赖 concept：测试自己用 ML 造带强制 qualifier 的全局 fact
（`Binding.qualify true "Q1"` 这种，使 `foo` 单独写不能解析到 `Q1.foo`），用
`Local_Theory.map_contexts` 或直接对一个 `ctxt` 调 `put_default_fact_qualifiers`。
每条用 `\<^assert>` 或 `Thm.eq_thm_prop` 比对，失败即 build 失败。

1. 命中：`["T.Q1"]`，`foo` 得到 `T.Q1.foo`。
2. 顺序：`Q1.foo`、`Q2.foo` 都在；`["T.Q1","T.Q2"]` 得 `Q1.foo`，`["T.Q2","T.Q1"]` 得 `Q2.foo`。
3. 越过不命中的 qualifier：只有 `Q2.bar`；`["T.Q1","T.Q2"]`，`bar` 得 `Q2.bar`。
4. 回到 stock：`refl` 得 `HOL.refl`。
5. qualifier 遮住同名全局 fact：全局 `baz` 与 `Q1.baz`；`baz` 得 `Q1.baz`，`T.baz` 得全局那条。
6. proof context 自己的 fact 优先：`Proof_Context.note_thms` 一条局部 `foo` 后，`foo` 得局部
   那条；Isar 里 `have foo: …` 后同样。另造带强制 qualifier 的全局 `Q1.this`、`Q1.assms`、
   `Q1.that`，分别断言：`have` 之后的 `this`、`lemma … assumes … shows` 证明里的 `assms`、
   `obtain` 之后的 `that` 都是局部的那条（三项各有撞名的全局 fact，去掉第 1 步各自都会失败）。
7. 带点的短名字：`sub.x` 得 `T.Q1.sub.x`。这条 fact 的两个 qualifier 都是强制的：
   `Binding.qualify true "Q1" (Binding.qualify true "sub" (Binding.name "x"))`。
8. 已带 qualifier 的名字：`Q2.foo` 得 `Q2.foo`。
9. 选择与 attribute：`foo(1)`、`foo[symmetric]`、`sym[OF foo]`、`@{thm foo}`、`thm foo`、
   `using foo`、`by (fact foo)`、`lemmas l = foo`。（原清单里的 `foo[of a]`、`foo[OF bar]`
   套不到不含变量、没有前提的测试 fact 上，换成前两种；`unfolding`、`declare` 解析名字的入口
   与 `using`、`lemmas` 相同（`proof.ML:775, 777`，`Pure.thy:583-596`），不另测。用户
   2026-11-11 交我自决。）
10. 继承：`Local_Theory.map_contexts` 放 qualifier 之后，同一个 `context … begin` 块里隔着
    `definition`、`lemma … proof - … have … by (rule foo) … qed`、嵌套的 `context begin … end`
    仍然生效（嵌套块内部和嵌套块结束之后各有一条断言）；块结束后不再生效。这一条用 theory target 代替 concept target，所以不在 lemma
    语句的 attribute 里用经 qualifier 才能找到的名字（2.4 节）；也不加断言那种失败的测试。
11. theory 新增的 fact：先取得 `ctxt`、放 qualifier，之后 theory 才新增 `Q1.late`，用
    `Proof_Context.transfer` 后的 context 能解析 `late`（对应 `fact_exists` 查第二张表）。
12. 空表：不设 qualifier 时 `foo` 报 `Undefined fact: "foo"`；设了但都不命中时报错文本与
    不设时相同（比对两次的 `ERROR` 文本）。
13. 动态 fact：`Q1.dyn` 是 `Facts.add_dynamic` 加的，`dyn` 能解析。
14. 打印与读回往返（2.3 节）：用第 5 条的布置和强制 qualifier。对被遮住的全局 fact `T.baz`
    和 qualifier 下的 `T.Q1.foo`，从两个打印函数各取一次名字：
    `#2 (Proof_Context.markup_extern_fact ctxt name)` 和
    `Pretty.pure_string_of (Proof_Context.pretty_thm_name ctxt (name, 0))`。断言每个字符串正好是
    `T.baz`、`foo`（缩短），且经 `Proof_Context.get_thms ctxt` 读回同一个 fact；不设 qualifier 时
    `T.baz` 打印成 `baz`、`T.Q1.foo` 打印成 `Q1.foo`。缩短的其余情形，qualifier
    `["T.Q1","T.Q2"]`，每项都断言字符串并读回：`Q1.one` 与 `Q2.one` 都在时前者打印 `one`、后者
    打印 `Q2.one`；`T.Q1.sub.x` 打印 `sub.x`；局部 `note foo` 之后 `T.Q1.foo` 打印 `Q1.foo`；
    `names_long` 打开时 `T.Q1.foo` 打印完整名字。另外五项，同样两个打印函数都断言并读回
    （最后一项除外）：
    (a) 第 11 条的 `Q1.late`（theory 在 context 建立后才新增）：`Proof_Context.transfer` 之后
    打印 `late`，不设 qualifier 时打印 `Q1.late`（对应"用哪张表"）；
    (b) 一条全名恰好是 `T.Q1` 的 theory 级 fact，qualifier `["T.Q1"]`：打印 `Q1`（不产生空名字）；
    (c) `T.Q1.nothing`：打印 `Q1.nothing`，且 `resolve_default_fact_qualifiers ctxt "nothing" = "nothing"`；
    另有 theory 级的 `T.nothing`，设了 qualifier 时打印 `T.nothing`（单独覆盖 `reads_back` 里
    对特殊名字的判断）；
    (d) `T.Q1.opt.y`，`Q1` 强制、`opt` 非强制：打印 `Q1.y`（缩短候选 `opt.y` 与 stock 的 `Q1.y`
    段数相同，用 stock 的）；
    (e) 无名 fact（内部名字 `""`）：设了 qualifier 时两个打印函数的输出与不设时相同。
    用 `pure_string_of` 的原因：批量构建全程开着 PIDE 打印模式
    （`isabelle_process.ML:138-139, 188`），`print_thm_name` 返回的字符串里夹着 YXML 标记
    （`pretty.ML:271-273, 510-514`），不能直接比对或读回；先例 `sledgehammer_prover_tactic.ML:77`。
15. 更短的后缀（2 节第 2 步）：`T.Q3.R.A.G.foo`（`R`、`G` 非强制）与 `T.R.A.G.foo`；qualifier
    `["T.Q3"]`，`A.G.foo` 得前者，读作 `Q3.A.G.foo`（只试 `qi.x` 时得后者）。另有 `T.O.Q3.G.bar`
    （`O`、`G` 非强制）：`T.Q3.G.bar` 不是它的名字，`Q3.G.bar` 是，但它不在 `T.Q3` 之下，所以
    `G.bar` 不经后缀读，`resolve` 返回 `G.bar`（不查"在 `qi` 之下"时得 `Q3.G.bar`）。

第 1、2、3、6、15 条同时直接断言 `resolve_default_fact_qualifiers` 的返回值。

不测的：PIDE markup 落在哪个 entity 上。批量构建里看不到 PIDE 报告；3.2 的"只调用一次
retrieve"由代码结构保证。

变异检查（按 MLML 记忆里的规矩，作用于测试本身）。九个变异，各自必须让所列的测试失败：

| 变异 | 应失败的测试 |
|---|---|
| `resolve` 里去掉"proof context 自己的 fact 优先" | 6 |
| qualifier 的顺序反过来 | 2 |
| `find_fact` 去掉 theory 那张表 | 11 |
| `extern_if` 的谓词换成 `K true` | 14（`T.baz`） |
| 缩短候选不过 `reads_back` | 14（`Q2.one`） |
| 两个打印函数里 `facts_of_fact ctxt name` 换成 `facts_of ctxt` | 14 (a) |
| `resolve` 和 `reads_back` 里都去掉 `special_fact` 的判断 | 14 (c)（`Q1.nothing`） |
| 只去掉 `reads_back` 里 `special_fact` 的判断 | 14 (c)（`T.nothing`） |
| 段数比较 `<` 换成 `<=`，或去掉比较 | 14 (d) |

变异在私有树里临时改、跑测试 session、改回，不提交。

## 5. feature repository

【已定】GitHub 仓库 `xqyww123/Default_Fact_Qualifiers`（公开，已建，BSD-3-Clause，照
`Sledgehammer_Fact_Trigger`），clone 在 `contrib/default_fact_qualifiers`。分支
`Isabelle2026/default_fact_qualifiers`，base `Isabelle2026/sledgehammer_fact_trigger`。
`new-tree` 已跑，私有树与 stock 树已就位，`.gitmodules` 和两棵树已 staged，尚未提交。

**现状（2026-11-11 晚，由会话 `Sledgehammer trigger` 记下；本段以下到「要加的文件」之前的
内容是更早的状态，以本段为准）**：写本计划的会话已退出。用户让 `Sledgehammer trigger` 会话
代做 base 迁移并接手照看本 feature。

- 第 1 版已打标签并推送：`Isabelle2026/default_fact_qualifiers/1`，private tree `ef59084`，
  feature repository `6a78377`。它建在 `sledgehammer_fact_trigger` 的第 2 版上。conda 试运行
  `43099235902` 全绿；正式发布那次运行 `43103517922` 被取消，所以**这个包从未上过频道**。
- 之后 `sledgehammer_fact_trigger` 出了第 3 版（`7de251e`，改
  `src/HOL/Tools/Sledgehammer/sledgehammer_{fact,util}.ML`、`src/HOL/Tools/try0_util.ML`，新增
  补丁 `src/HOL/Tools/Metis/metis_tactic.ML`；已在频道上，包 2026.0.3）。
- base 迁移已做（SKILL 3.3）：合并第 3 版，没有冲突，提交 `e0b9191`，已推送；stock 树在
  `7de251e`，base tag 是 `Isabelle2026/sledgehammer_fact_trigger/3`。本 feature 相对新 base 仍
  只改 `src/Pure/Isar/proof_context.ML`。
- 合并后在私有树里建成：HOL、`Default_Fact_Qualifiers_Test`，以及 base 的测试会话
  `Sledgehammer_Fact_Trigger_Test`（它比对 Sledgehammer 和 Metis 印出的事实名字，本 feature 改
  的正是名字的读法和印法；两者叠在一起都通过）。
- 发布检查清单（SKILL 3.4 第 2 步）在 `e0b9191` 上只读地跑过，五项、文件清单、签名检查都
  通过。**没有在新 base 上发布**：要发布得出第 2 版，等用户下令。
- 发布流程变了（补丁工具 1.1.0，已在频道上）：`features` 输入写成
  `xqyww123/Default_Fact_Qualifiers@Isabelle2026/default_fact_qualifiers/<m>`，流程里不再有
  feature 表，下面第 6 节第 9 步说的「在 `release-features.yml` 里加一行」不再需要。
- 已在 MLML 注册为 submodule。`global_form` 和 `light_locale` 也直接建在
  `sledgehammer_fact_trigger` 上。

base 的旧状态（2026-11-11 早）：本分支已合并 `sledgehammer_fact_trigger` 的第 2 版（tag
`Isabelle2026/sledgehammer_fact_trigger/2`，`10d0506`，含 `fast_abbrev_printing/2`），stock 树
在 `10d0506`，base tag 已有。私有树的提交：`cbc25de`（实现）、`ef59084`（合并第 2 版）。
base 改的六个文件都在 `src/HOL/Tools/` 下，与本 feature 改的 `proof_context.ML` 不相交。

实施档案（2026-11-11）：实现与测试已完成；合并后 HOL 与 `Default_Fact_Qualifiers_Test` 建成；
第 4 节的九个变异各自在所列的测试处失败（变异在合并第 2 版之前的 `ffe3a04` 上跑的）；代码
评审一轮，五条意见已处理。未做：发布（SKILL 3.4）、在 MLML 注册 submodule、light_locale
改 base。

要加的文件（SKILL 3.6 第 4 步），都是新文件，提交前逐个请用户批准：

- `init.sh`（两行，照抄）
- `.gitattributes`（`*.patch -text`）
- `README.md`（英文；文案提交前给用户过目）
- `tools/patched_files.txt`、`tools/signature_additions.txt`（按 3.4 第 3 步生成）
- `tools/required_sessions.txt`（`HOL`、`Default_Fact_Qualifiers_Test`）
- `tools/release_build.sh`（照 `sledgehammer_fact_trigger` 的）
- `tools/license.txt`
- `tests/ROOT`、`tests/Default_Fact_Qualifiers_Test.thy`
- `ai-artifacts/DEFAULT_FACT_QUALIFIERS_PLAN.md`（本文件）

## 6. 步骤与各自需要的命令

每一项"待令"都要用户单独下令，不能由上一项的许可推出。

1. 推送新分支（SKILL 3.6 第 3 步要求立刻请示）：
   `git -C contrib/default_fact_qualifiers/worktrees/Isabelle2026-default_fact_qualifiers push -u origin Isabelle2026/default_fact_qualifiers`。**待令。**
2. 在私有树里改 `proof_context.ML`（3 节），写测试 theory（4 节）。
3. 构建。改的是 Pure，所以私有树要从 Pure 起重建 HOL，再建测试 session：
   `(export ISABELLE=$PWD/contrib/default_fact_qualifiers/worktrees/Isabelle2026-default_fact_qualifiers/bin/isabelle; cd contrib/default_fact_qualifiers && bash tools/release_build.sh)`。
   **待令**（`isabelle build`）。构建前查 `pgrep -f "[I]sabelle_Tool build"`，每 10 分钟内看一次。
4. 变异检查（4 节末），每个变异又是一次构建，含在第 3 步的命令授权里还是另行授权，**请用户明示**。
5. 评审实现（MLML CLAUDE.md 的 typical review workflow）。
6. 私有树提交、feature repository 的注册提交、推送：**各自待令**；新增文件逐个批准。
7. 在 MLML 注册 submodule（SKILL 3.6 第 6 步）：**待令。**
8. 把 light_locale 在 Isabelle2026 上的 base 从 `sledgehammer_fact_trigger` 改成
   `default_fact_qualifiers`（SKILL 3.7）：属于 light_locale 的会话，**待令**，不在本计划内。
9. 发布（SKILL 3.4）与在 `release-features.yml` 里加一行：等 base 发布之后，**待令。**

## 7. 等用户决定的点

1. （已定，见 2 节第 1 步。）
2. （已定：打印缩短要做，见 2.3 节；补全不变、没有 Isar 语法，见 2.5 节。）
3. （已定：三个 ML 名字与整串替换的 `put`，见 3.1 节。）
4. 4 节的变异检查是否做、构建授权怎样给。
