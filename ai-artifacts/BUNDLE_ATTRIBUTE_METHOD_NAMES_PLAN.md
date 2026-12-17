# bundle、attribute、method 的名字也走 default fact qualifiers

【标记】【作者】= 作者定的，附时刻（UTC）；【自决】= 会话 B3 在作者的委托下定的。没有标记的是事实或做法。
委托：作者 2026-12-12 05:23:54 对会话 B3「第八条的修法交给你自决了，需要写一个方案走方案评审之后写代码并代码评审」，并指出应放在本 feature 里。
本文件只写这一处扩展。feature 本身的设计在 `DEFAULT_FACT_QUALIFIERS_PLAN.md`，下面简称"原计划"。
状态：方案评审一轮（2 个评审员、6 个辩护、裁判）已过，六条意见全部照裁判的写法改进了本文件。代码与测试已写在私有树与 `tests/` 里：Pure、HOL 与测试 session 构建通过；
代码评审一轮（2 个评审员、3 个辩护、裁判）接受了代码，只改测试，已照改。第 5 节的十个变异各自在所列的测试处失败（2026-12-12）。

## 1. 要解决什么

一句话：**context 带着一串 qualifier 时，bundle、attribute、method 的短名照 fact 的短名同样的规则读。**

今天 qualifier 只管 fact。在 concept 的块里（concept 的 target 把查找链 `[T.group, T.monoid, …]` 放进 context），在 `monoid` 的块里声明的东西现在这样读：

| 在哪里 | fact `foo` | attribute、method `foo` | bundle `b` | bundle `monoid.b` |
|---|---|---|---|---|
| 声明它的块 | 可以 | 可以 | 可以 | 报错 |
| 同一个块，写过一条带 `(in …)` 的命令之后 | 可以 | 报错 | 报错 | 可以 |
| 重开的 `monoid` 的块 | 可以 | 报错 | 报错 | 可以 |
| 后代 `group` 的块 | 可以 | 报错 | 报错 | 可以 |

attribute、method 的长名 `monoid.foo` 处处可以。`named_theorems foo` 声明一条动态 fact 和一个 attribute，前者今天就走 qualifier，后者不走。

原因：
- 短名只记在声明它的那个 context 里。带 `(in …)` 的命令使块从 theory 重建（`Named_Target.exit_global_reinitialize`），重开的块也从 theory 建，都只有 theory 的表。
- stock 的 locale 在打开时重放它的 declaration，所以短名还在；concept 不重放（作者 2026-11-22 定）。
- bundle 的长名在声明它的块里读不出：块里那一份叫 `local.b`，`T.monoid.b` 只在 theory 的表里，而 bundle 的表不像 fact 那样回头看 theory。
  attribute、method 经 `Entity.define`，它把 theory 的表并进块的各层，所以没有这个问题。

实测（stock HOL 的 locale，2026-12-12）：声明的块里 `b` 读成 `local.b`，`L.b` 读不出；`(in …)` 之后 `L.b` 读成 `T.L.b`；`named_theorems nt` 的 attribute 在声明的块里读成 `T.L.nt`。

**做完以后**：上表每一格都可以。跨 theory 时还要第 7 节第 7 步那处 concept 的改动：
今天一个块只有存了 fact，它的前缀才进后来的块的查找链；只声明 bundle、attribute、method 的块不进，`named_theorems` 的动态 fact 今天就因此读不出。

## 2. 规则

设 context 的 qualifier 是 `[q1, …, qn]`，用户写了 bundle、attribute 或 method 的名字 `x`。取第一个成立的：

1. `x` 指 context 自己的东西，结果就是它。有两种：
   - context 自己的条目，内部名字以 `local.` 开头：证明里的 fact、块里的 bundle；
   - context 自己起的别名，这时 `local.x` 指的也是同一个东西：块里声明的 attribute、method、`named_theorems`，
     Eisbach 的 `methods` 参数、`uses` 名字与递归调用的方法名。
2. 对第一个使 `qi.x` 存在的 `i`，结果与用户亲手写 `qi.x` 相同（2026-12-17 起另试 `qi` 更短的后缀，
   见 `DEFAULT_FACT_QUALIFIERS_PLAN.md` 2 节第 2 步；三类名字共用同一个函数）。
3. 否则照 stock 读 `x`，包括报错文本和补全建议。

fact 与这三种名字共用这一条规则、一份实现。`n = 0` 时走 stock 的代码路径，行为不变。

**第 1 步比原计划宽了"别名"这一种**，所以 fact 的读法也跟着宽一点。【作者 2026-12-12 08:55:38「同意」】
- 原计划那一步的用意不变：context 自己的 fact 优先。今天受它保护的，一个都不少。
- 只影响块里声明的动态 fact，并且改掉今天的一个错：concept 的块里写 `method m uses assoc = …`，祖先恰好有一条 fact 叫 `assoc` 时今天被拒绝。
- 没有这一种的话，`method solve methods m = (m; simp)` 里的 `m` 会不出声地变成祖先的同名方法，递归调用也会跑到祖先那里去。

**"`qi.x` 存在"看哪张表**：
- attribute、method：context 的表（`Entity.define` 已把 theory 的并进来）。
- bundle：context 的表并上 theory 的表，context 自己的名字在前；只在带 qualifier 的 context 里并，没有 qualifier 时 stock 的行为一点不变。

**后果**（与 stock 的 locale 相同）：
- 排在前面的 qualifier 遮住后面的，qualifier 遮住同名的全局名字，不报歧义、不警告。要被遮住的那个，写长名。
- 在 concept 的块里声明一个与 Isabelle 自带的同名的 attribute 或 method（如 `standard`、`simp`），它在这个 concept 及其后代的块里就顶替自带的。

## 3. 不做的事

- **别的种类的名字不动**：常量、类型、class、locale、simproc、ML antiquotation。常量与类型的短名由 concept 的 D 区与类型名的机制管；块里的 `simproc_setup` 不支持（作者 2026-11-22）。
- **`context C opening b begin` 里的 `b` 仍要写长名**：它在块打开之前、在 theory 上读（`Target_Context.prep_includes`），那里没有 qualifier。stock 的 locale 也是这样。
- **打印不改**：`print_bundles`、`print_attributes`、`print_methods` 和 attribute 的打印照 stock 印，印成 `monoid.b`，读得回来。
  - 唯一读不回的情形：全局的 `b` 被 `monoid.b` 遮住时，在块里仍印成 `b`。fact 那边为这种情形改了打印，因为 fact 的名字会被 Sledgehammer 等印给用户照抄；这三种名字没有这种用处，不为它加代码。
  - 声明 bundle 的那个块里，`print_bundles` 会把它多列一次，用长名，因为长名在那里现在读得出。
- **补全不改**，与原计划 2.5 节相同。
- **接口的名字不改**：`default_fact_qualifiers`、`put_default_fact_qualifiers` 照旧，虽然这串 qualifier 现在不只管 fact。

## 4. 实现

改五个文件，都在 `src/Pure/Isar/` 下：`proof_context.ML`（已是本 feature 的补丁文件）、`token.ML`、`attrib.ML`、`method.ML`、`bundle.ML`。
代码对照本 feature 的私有树 `eac6d19`。

### 4.1 `proof_context.ML`：规则，与照它查一张表

    (*The name that the default qualifiers choose for xname.  find: the internal name of the entry
      that a name denotes, if there is one.  The context's own names come first: an entry local.*,
      or an alias that the context has made, which local.xname denotes as well*)
    fun resolve_default_qualifiers ctxt find xname =
      (case default_fact_qualifiers ctxt of
        [] => xname
      | qualifiers =>
          let
            fun qualify q = Long_Name.append q xname;
            fun own name =
              is_some (Long_Name.dest_local name) orelse
              find (qualify Long_Name.localN) = SOME name;
          in
            if (case find xname of SOME name => own name | NONE => false) then xname
            else the_default xname (find_first (is_some o find) (map qualify qualifiers))
          end);

    fun resolve_default_fact_qualifiers ctxt xname =
      if is_some (special_fact xname) then xname
      else resolve_default_qualifiers ctxt (find_fact ctxt) xname;

    (*Name_Space.check, with the default qualifiers of a proof context*)
    fun check_entity (context as Context.Proof ctxt) table (xname, pos) =
          let
            fun find x =
              let val name = Name_Space.intern (Name_Space.space_of_table table) x
              in if Name_Space.defined table name then SOME name else NONE end;
          in Name_Space.check context table (resolve_default_qualifiers ctxt find xname, pos) end
      | check_entity context table arg = Name_Space.check context table arg;

signature 里加一项，`resolve_default_qualifiers` 不导出：

    val check_entity: Context.generic -> 'a Name_Space.table -> xstring * Position.T -> string * 'a

- 不单用"`local.x` 与 `x` 指同一个"来判断：两个 qualifier 都可省的本地名字 `local.a.P.y` 读作 `P.y` 时，没有 `local.P.y` 这个写法，会失去原计划给它的保护。
- `check_entity` 与 `Name_Space.check` 同类型，所以调用处只换函数名，不必自己先换名字、再记得去同一张表里查。

### 4.2 `token.ML`：`check_src` 由调用方给查名字的函数

`attrib.ML` 与 `method.ML` 都经 `Token.check_src` 查名字。`token.ML` 在 `proof_context.ML` 之前加载，所以函数由调用方传进来。

    fun check_src_with check ctxt get_table src = …
      (*今天的 check_src，只把其中的 Name_Space.check 换成 check*)

    fun check_src ctxt = check_src_with Name_Space.check ctxt;

signature 里加：

    val check_src_with:
      (Context.generic -> 'a Name_Space.table -> xstring * Position.T -> string * 'a) ->
      Proof.context -> (Proof.context -> 'a Name_Space.table) -> src -> src * 'a

别的调用方（ML antiquotation、document antiquotation、`term_style.ML`、`generated_files.ML`）照旧调 `check_src`。

### 4.3 `attrib.ML` 与 `method.ML`

`attrib.ML`：

    fun check_name_generic context = #1 o Proof_Context.check_entity context (Attributes.get context);

`check_src` 里用 `Token.check_src_with Proof_Context.check_entity ctxt get_attributes src`。`method.ML`：`check_name` 里同样换，另有

    fun check_src ctxt =
      #1 o Token.check_src_with Proof_Context.check_entity ctxt (get_methods o Context.Proof);

查过的 attribute 与 method 存的是内部名字，所以在 theory 上再求值时不再读名字，原计划 2.4 节那种"背景 theory 上再解析"的问题在这里没有。

### 4.4 `bundle.ML`

    (*with default qualifiers also the bundles that the theory got after the context was made, as
      Entity.define does for attributes and methods; the context's own names come first*)
    fun get_all ctxt =
      let val table = get_all_generic (Context.Proof ctxt) in
        if null (Proof_Context.default_fact_qualifiers ctxt) then table
        else
          Name_Space.merge_tables
            (get_all_generic (Context.Theory (Proof_Context.theory_of ctxt)), table)
      end;

    fun check ctxt = #1 o Proof_Context.check_entity (Context.Proof ctxt) (get_all ctxt);

    fun get ctxt = Name_Space.get (get_all ctxt);

`extern`、`print_bundles` 今天就用 `get_all`，不用动，所以读、取、印用的总是同一张表。先例：`Entity.transfer`、`Proof_Context.transfer_facts` 也是 theory 的在前、context 的在后地并。

### 4.5 时间

没有 qualifier 的 context：每次读名字多一次 `Proof_Data` 读取和一次空表判断。带 `n` 个 qualifier 的：每个名字至多 `2 + n` 次查表，bundle 另加一次并表（新开的块里两张表是同一张，立即返回）。不解析项，不碰定理。没有量过。

## 5. 测试

新的 `tests/Bundle_Attribute_Method_Test.thy`，用 ML 造带强制 qualifier `Q1`、`Q2` 的三种全局名字；第 10 (e) 条是 fact，加在现有的 `tests/Default_Fact_Qualifiers_Test.thy` 里（6b）。
`tests/ROOT` 加 `sessions "HOL-Eisbach"`。第 1 到 6 条三种名字各查一遍；失败即 build 失败。

1. 命中：`["T.Q1"]` 下 `foo` 读成 `T.Q1.foo`（`check_name`、`check_src` 都查）。
2. 次序：`["T.Q1", "T.Q2"]` 与反过来，`foo` 各读成排在前面的那个；只有 `Q2.bar` 时越过 `Q1`。
3. 遮住：全局 `baz` 与 `Q1.baz` 都在，`baz` 读成后者，`T.baz` 读成前者。
4. 长名：`Q2.foo` 读成 `T.Q2.foo`。
5. 读不出时，报错文本与没有 qualifier 的 context 里相同。
6. 没有 qualifier 时 `foo` 报 stock 的错。
7. bundle 的并表：先取得 context，之后 theory 才加 `Q1.late`，`Proof_Context.transfer` 之后 `late`、`Q1.late` 都读得出，`Bundle.get` 取得到；没有 qualifier 时 `Q1.late` 照 stock 报错。
   另：取 context 之前 theory 已有 `T.P.Q1.late2`（`P` 可省，所以也读作 `Q1.late2`），之后才有 `T.Q1.late2`：`Q1.late2` 读成后者，与从 theory 新建的 context 相同。
8. context 自己的 bundle 在前：块里声明的 `foo`（`local.foo`）与 `Q1.foo` 都在时读成前者；它的长名 `T.foo` 在这个块里也读得出（第 1 节表里第一行最右一格）。
9. Isar 里：带 qualifier 的块里写 `unbundle b`、`include b`、`lemma … includes b`、`[foo]`、`[[cfg]]`、`apply foo`、`by foo`；`lemma x [foo]: …` 在 theory target 上也通过（对照原计划 2.4 节 fact 的情形）。
10. context 自己的别名在前。`Q1.foo` 是一个总是失败的方法：
    - (a) 块里声明的 attribute `foo`、method `foo` 读成自己的；`private` 的也是；
    - (b) `method twice methods foo = …` 用的是它的参数；
    - (c) 递归的 `method foo = … foo …` 调的是自己；
    - (d) 静态 fact `Q1.foo` 在时，`method m uses foo = (rule foo)` 被接受，用的是传进来的 fact；
    - (e) fact `local.a.P.y`（`a`、`P` 可省）与 `Q1.P.y` 都在时，`P.y` 读成前者。

变异（在私有树里临时改、跑测试、改回，不提交），各自必须使所列的测试失败：

| 变异 | 应失败 |
|---|---|
| `own` 去掉别名那一半 | 10 (a) 到 (d) |
| `own` 去掉 `dest_local` 那一半 | 10 (e) |
| 第 1 步整个去掉 | 8 |
| qualifier 的次序反过来 | 2 |
| 两个 `check_name` 用回 `Name_Space.check` | 1 |
| `attrib.ML` 的 `check_src` 用回 `Token.check_src` | 1（attribute source） |
| `method.ML` 的 `check_src` 用回 `Token.check_src` | 1（method source） |
| `get_all` 不并 theory 的表 | 7 |
| `get_all` 不看有没有 qualifier 就并 | 7（第一段最后一句） |
| 并表的两个参数对调 | 8 |

在 concept 那边加的测试，归 concept A1，用真正的 `concept` 块，跨三个 theory：
- 第一个声明 `monoid` 与 `group`。
- 第二个里，`monoid` 的一个块只存一个 bundle、一个 `named_theorems`、一个 `attribute_setup`、一个 Eisbach 的 `method`，不写 lemma、`open_bundle`、`unbundle`（它们会走 `notes`）；
  随后 `group` 的块里用短名读它们，连同那条动态 fact。
- 一个旁支 theory 里，打开的 `group` 的块里写 `method (in monoid) m = …`，然后用 `m`。
- 第三个里，重开的 `monoid` 的块与 `group` 的块读这些名字；另加实例上下文里的一例。
- 变异：去掉第 7 节第 7 步 `setup` 里的那一行，这些测试必须失败。

## 6. 文档与登记

- `README.md`：开头与"How a name is read"一节写明这串 qualifier 也管 bundle、attribute、method，第 1 步照第 2 节改宽，写明第 3 节不做的事；
  接口一节加 `Proof_Context.check_entity`、`Token.check_src_with`，并写明自己查这三种名字的代码要用 `check_entity`。
- `tools/patched_files.txt`、`tools/signature_additions.txt`：照技能 isabelle-patch-feature 3.4 第 3 步重新生成。
- 原计划：第 2 节第 1 步照第 2 节改宽；1 与 2.5 节加一句指向本文件。
- concept 的 A 区计划 7.6 节与 2.6 节（"短名只在定义的块里认"，作者接受过的那条代价不再存在）、`CONCEPT_BLOCK_NOTES_PLAN.md` 第 44–45、422–428、638 行，由 concept A1 在合并之后改。

## 7. 步骤与各自需要的命令

1. 方案评审，照裁判改本文件。**已做。**
2. 在本 feature 的私有树里改代码、写测试。**已做。**
3. 构建私有树的 Pure、HOL 与 `Default_Fact_Qualifiers_Test`，以及变异检查的重复构建（改的是 Pure，所以每个变异都要重建 Pure 与 HOL）。**已做**【作者 2026-12-12 08:55:33「批准」】。
4. 代码评审。**已做。**
5. 提交私有树与 feature repository（本文件是新文件）。**待作者下令。**
6. 把新的提交沿 base 一级一级合并上去：`global_form` → `generic_mksimps` → `extended_cong` → `concept`。别的建在 `global_form` 上的 feature（`dot_syntax` 等）以后各自合并。
   每一级的合并提交与构建**待作者下令**，合并前通知各会话。五个文件里本 feature 改的地方，上面几级都没有改，预计没有冲突。
7. concept A1 改 `contrib/concept/concept_package.ML`，不依赖第 6 步，可以先做：
   - `record_prefix` 从 `notes` 移到 target 的 `setup`，即块一打开就登记它的前缀，那时 theory 的 naming 还是自己的：

         fun setup thy0 =
           let
             (*later blocks find by its short name whatever this block stores: its prefix is recorded
               in the naming of the theory, which the theory has here*)
             val thy = record_prefix (whose_name whose) path thy0;
             val ctxt = Proof_Context.init_global thy |> …   (*其余照旧；lookup_chain 用这个 thy*)

   - `own_prefixes` 与声明处（1177 行）、`concept_instance.ML` 148 行的登记留着；`concept_instance.ML` 1291–1294 行那一处因此多余，由 concept C 确认后删去。
   - 注释与 A 区计划里"存 fact 时登记"的说法改成"声明或块存东西的前缀"。
8. concept A1 在合并之后加第 5 节末的测试、改第 6 节所列的计划文字。
