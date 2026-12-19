# Final production verification — final-1794772923

## Result

A fresh production run completed the approved `attested-trusted-exports` route successfully. Capture, complete export, full Comparator/all-six-kernel checking, and verify-only all exited 0. The run is evidence for the main agent’s independent completion decision; this worker does not alter or promote any prior run.

Run: `local/final-verification/final-1794772923`  
Captured Git commit: `2ae6f163e73d5a2b6ab4c1c1422c026c3741fb3b`. The live `HEAD` was the same commit at capture.  
Policy: `coord/verification-policy.json`, SHA-256 `fef5bda92580f44d88e280ae38a832e47f218733bdbfece927a99c9c166f6c76`; decision evidence `coord/decisions/1794762663-human-approvals.json`, SHA-256 `f7ed8dfa017f5d63d14ccee4a700be7628b6840dd944e2dde8a55a7ffa7b2741`.  
The approved route trusts the local export/check processes and retained attested inputs, keeps sandbox disablement explicit, and makes no adversarial-code-isolation claim.

## Required stage sequence and outer receipts

The worker was already inside `sheafexp.slice` (`/proc/self/cgroup` recorded in every outer and child receipt), so the commands were run directly from the project directory; the `run.sh` wrapper was unnecessary under the stated “when not already in the slice” rule. The exact installed invocations were:

```text
python3 tools/verification/capture_snapshot.py local/final-verification/final-1794772923
python3 tools/verification/final_exports.py local/final-verification/final-1794772923
python3 tools/verification/final_checks.py local/final-verification/final-1794772923
python3 tools/verification/final_checks.py local/final-verification/final-1794772923 --verify-only
```

| stage | exit | duration | outer receipt SHA-256 | stdout SHA-256 | stderr SHA-256 | cgroup |
| --- | --- | --- | --- | --- | --- | --- |
| capture | 0 | 117.218s | 9e49ed20665e88007c58ded08744b29fd34c3c0200e3b398c3f4cb9b17297376 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | 0::/sheafexp.slice/run-r996670c1836d4ff2bf05ecf441150690.scope |
| exports | 0 | 409.149s | 4fcdb45046875dd350771a7e583886bf9c27e84bde8c20e3aa2c4d1a7ec84218 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | 0::/sheafexp.slice/run-r996670c1836d4ff2bf05ecf441150690.scope |
| checks | 0 | 2152.057s | abf7f60e8f54eb373dd8b40e6f091bb8874dac3338cb1e4d8e043b0db01aabb3 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | 0::/sheafexp.slice/run-r996670c1836d4ff2bf05ecf441150690.scope |
| verify-only | 0 | 172.730s | bbe04609e8a6ea15bda6b244c802a518be364599ef8c649ef5e7ff1fed3bf355 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855 | 0::/sheafexp.slice/run-r996670c1836d4ff2bf05ecf441150690.scope |

Outer records are the four immutable sandbox files `execution/{capture,exports,checks,verify-only}.command.json` with their paired stdout/stderr files. Every outer stdout/stderr was empty (SHA-256 `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`), with no timeout or launch error. The exact argv, project cwd, timestamps, cgroup, timeout and thread fields are in those records.

## Captured artifacts and exact input binding

| artifact | bytes | SHA-256 |
| --- | --- | --- |
| snapshot.json | 38995037 | 2bfc6490ce8eb9255def99617a79c42f0713b1989accc09e34cffb147f136275 |
| capture-receipt.json | 352 | f1e67bebd35ca422c7b2ffad3786bba587570fce34e85ee5d87718dfc04825f1 |
| exports/export-receipt.json | 98485 | a5126058b16dd7ae4391fb196883789d0d053a147c49d656b9513340a28ef426 |
| exports/cohort-plan.json | 24183 | b8df145d485c3fc903d257039e333dc4a084d85aa26d6c3b56a5b63506b79b55 |
| exports/challenge.ndjson | 143526099 | ecf9e4709e9e03b50eae4c682d32eba3024c2895d3fc588b5c5f1188a88cbdc8 |
| exports/solution.ndjson | 245934344 | 5f7ad592eb9c5a499241e62d11cab0c81b0df5fd8e74493aa3fc63a4c4a0399e |
| checks/check-receipt.json | 192697 | 5bf71715036b7f2c254d88934fe5105f7bb4390a587c3b90879760c4848b6e00 |

The captured frozen build passed with `499` sources, `499` published modules, `3992` published files, and `skipped_modules = []`. Its transcript is `local/frozen-cache/logs/1794765362906069085-1943383.log` (123340 bytes, SHA-256 `df70491fca8b3848229e7ac57edc85e1466acdca3d1fd0c3f45e5b88b78d3c0a`). No Mathlib rebuild or redundant library build was started.

The snapshot binds `499` canonical Lean sources, `3300` accepted input files, `41` runtime tool sources, `157,236` captured Lean-tree entries, `58,536` artifact-only package entries, and `18,583` toolchain entries. All stage scripts rechecked these inputs and cache hashes before success.

Persistent Lake configuration cache equality was captured and rechecked. The exact non-lock entries were:

- `1/lakefile.olean`: `53b3efe9eab9dfd3e764797b57e3f09e86659001b53b859f4b1e37a2f7e26b28`
- `1/lakefile.olean.trace`: `ec72a5f1a424ed022f79142aa6b592cbd6f363a659d2a457aa6c44a113772b2c`
- `5/lakefile.olean`: `e35486da0ecf6b1ca6fc62cd3cd7f64186471e039791162586aea7da61960547`
- `5/lakefile.olean.trace`: `a0293d2d61ce2abced65d5595e61028dc9b279ddf2bd4885300351e40529b3ea`
- `@directory:1`: `directory`
- `@directory:5`: `directory`

The snapshot cache source is `lean/.lake/config`; no cache entry drift occurred.

## The 13 target name, statement, and review locks

The captured comparator configuration has `challenge_module = Challenge`, `solution_module = TargetsCheck`, exactly 13 theorem names, no definition holes, and permitted axioms in this exact order: `propext`, `Classical.choice`, `Quot.sound`. The independent Challenge hash is `2c9a5d084edd8b59`; the Challenge and solution export streams are bound above.
| target | declaration | statement fingerprint | review verdict | accepted review report SHA-256 |
| --- | --- | --- | --- | --- |
| paper-10.11 | Paper.finiteBranchRepresentations | 5e79b3b722c19cfe | locked | 97de24371e9050e7bd98699b654c68ef071632210d627d7a2b5820130887c403 |
| paper-10.14 | Paper.topologicalCriterion | 3c583bf5952ae0a6 | locked | 227645ee207ae7d2befa46402bbfa436bca96c3e5da66d3d652892304bc729b6 |
| paper-10.16 | Paper.boundedSite_comparison_sameFunctor | b2cfc5b5f616a8cf | locked | 22013550b729244de4fb928e091fd603377d6be11385e6b908fcc3854a607dc4 |
| paper-10.17 | Paper.exists_retractClopenObstruction | 8d7caedf17ef990a | locked | ea9e2c0c3de3bf68f497e6567cffba79c283913bc2d5eba95c0931af68bf71b2 |
| paper-10.18 | Paper.exists_nonfree_compact_projective | 24e617963872e970 | locked | 0e4b0735198722b8b9d2b17b12659e27157630269b67136c8b2ece6c6f4cead5 |
| paper-3.29 | Paper.Tree.conditional_exclusion | f9bfd13d1d1497aa | locked | 1b4d2b7692a6c891acbfb9853baa4046593527c83ce718f514d149a73bbf2c70 |
| paper-4.12 | Paper.tree_family | 6075b22cb4fe80d5 | locked | edbd9cf33750b83f3ad0103f0acd66965ac93587af6f408ef005f1fd56f28e5c |
| paper-4.19 | Paper.adjoin_fixed_external_parameters | 8d28e841fc6566c6 | locked | d0eb37f39f77c156dea06cd213e28cc55997421c8c63d3fd46d432eb601961ae |
| paper-4.20 | Paper.three_similar_successors | 0d0dfe80043f7fab | locked | e5449baa9f6102e5e998b1616775e5dbbf1ebd30b1cc158edfe297bdc8de7f46 |
| paper-5.1 | Paper.no_embedding_of_ordinaryRepresentation | 23e09ca5991d9609 | locked | 4bdadd0eeaeb779a130984a60e4d15e75b92615286518b92f5d4694eff9f01f5 |
| paper-7.14 | Paper.exists_ordinary_tree_stage_codes | 49a6c9265f101da9 | locked | f9ad9474e16262de95db07a22059b109c992d5c3903e4459d150fb2dc779e177 |
| paper-7.21 | Paper.treeAlgebra_not_embeddable_complementary_interval_of_sourceCompatible | dfab2b7a426b3a8f | locked | 34d08c60f3982cffa0d2f1e5ef5ce1d13397249c7ba085ca89b421f00de629d7 |
| paper-8.2 | Paper.exists_booleanRetractionObstruction | 393c01438b96080f | locked | 94e5525eb17ddfec8f790f1cb6ec2ff4649f29ed6acaf5cbd174e7aa2d14b4eb |

These are the 13 current target names/types/universes represented by the captured Challenge/comparator inputs; every semantic review record is `locked`, and each report digest matches the copied accepted-evidence report.

## Complete retained export cohorts, roots, closures, and visibility accounting

The exporter planned 15 independent cohorts: the target import closure and one cohort for each retained standalone module. The complete canonical module set is owned exactly once. Every inventory uses `olean_level = private` and `selection = complete-safe-proof-closure/v1`; every proof closure is closed, reachable from its recorded safe roots, and exactly equals its emitted NDJSON declarations. Private, internal, and compiler-generated declarations remain in the inventories and proof closures; no visibility or generated-name filter was applied. The inventory has no separate generated flag, so generated names are retained verbatim in the exact inventory/NDJSON files.

| cohort | root | owned modules | inventory declarations | safe selected | partial implementations | private rows | internal rows | closure roots | proof nodes | dependency edges |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| targets | TargetsCheck | 484 | 3656 | 3631 | 25 | 665 | 1450 | 3664 | 35043 | 930238 |
| module-0000 | Paper | 1 | 0 | 0 | 0 | 0 | 0 | 33 | 590 | 5811 |
| module-0001 | Paper.BooleanAlgebra.CellRestriction | 1 | 15 | 15 | 0 | 7 | 7 | 48 | 2777 | 40508 |
| module-0002 | Paper.BooleanAlgebra.CompletionOrdinaryRepresentation | 1 | 1 | 1 | 0 | 0 | 0 | 34 | 6864 | 113669 |
| module-0003 | Paper.BooleanAlgebra.Expansion | 1 | 5 | 5 | 0 | 0 | 4 | 38 | 5155 | 84565 |
| module-0004 | Paper.BooleanAlgebra.FiniteIntervalRepresentation | 1 | 6 | 6 | 0 | 3 | 3 | 39 | 4140 | 63745 |
| module-0005 | Paper.BooleanAlgebra.LegacyCellEquation | 1 | 17 | 17 | 0 | 14 | 14 | 50 | 5219 | 85810 |
| module-0006 | Paper.BooleanAlgebra.LegacyIntervalTerms | 1 | 77 | 75 | 2 | 19 | 32 | 108 | 2861 | 46086 |
| module-0007 | Paper.BooleanAlgebra.OrdinaryRepresentation | 1 | 3 | 3 | 0 | 0 | 0 | 36 | 2291 | 25166 |
| module-0008 | Paper.BooleanAlgebra.Terms | 1 | 69 | 68 | 1 | 0 | 8 | 101 | 2636 | 37969 |
| module-0009 | Paper.BooleanAlgebra.ThreePair | 1 | 3 | 3 | 0 | 0 | 1 | 36 | 1366 | 15200 |
| module-0010 | Paper.CategoryTheory.BoundedPointwiseSmall | 1 | 8 | 8 | 0 | 0 | 5 | 41 | 8420 | 150804 |
| module-0011 | Paper.CategoryTheory.ColimitPreservation | 1 | 1 | 1 | 0 | 0 | 0 | 34 | 9731 | 166085 |
| module-0012 | Paper.Codes.TreeStageTypeTransfer | 1 | 5 | 5 | 0 | 0 | 0 | 38 | 10369 | 188100 |
| module-0013 | Paper.Tree.TaggedSum | 1 | 30 | 30 | 0 | 12 | 16 | 63 | 2381 | 27394 |

Aggregate coverage: `3896` declaration rows, `3868` safe selected rows, `28` compiler partial implementation rows, `0` unsafe rows, and `498` retained modules. The inventory aggregate is 3,896 rows / 3,868 safe / 28 partial / 0 unsafe / 0 project custom axioms; safe private rows are 720 and safe internal rows are 1,512 (the raw internal count is 1,540, with the 28 partial implementations excluded). The retained safe proof closures contain 99,843 cohort-local proof nodes, 4,363 closure roots, and 1,981,150 recorded dependency edges.

The 28 partial compiler implementations are accounted for only under the adopted exact compiler-recipe/counterpart rule and are excluded from safe roots: 25 in `targets`, 2 in `module-0006` (`Paper.BooleanAlgebra.LegacyIntervalTerms`), and 1 in `module-0008` (`Paper.BooleanAlgebra.Terms`). All have matching safe counterparts; none is present in any proof closure. Unsafe declarations and project custom axioms are zero.

Collision coverage is exact and preserved as `coverage.duplicate_names` in the export receipt: 71 colliding name groups, 64 pair groups and 7 triple groups (149 declaration rows), each isolated across its owning cohorts. Declaration-free retained modules are `Paper, Paper.BooleanAlgebra.DirectProduct, Paper.Topology.ExtremallyDisconnected, TargetsCheck`. The complete 71-group name→owner mapping, every module row, every private/internal/generated row, every closure root, and every dependency edge is bound by `local/final-verification/final-1794772923/exports/export-receipt.json` (SHA-256 `a5126058b16dd7ae4391fb196883789d0d053a147c49d656b9513340a28ef426`) and the 15 inventory files.

## Comparator and all-six kernel evidence

The checker receipt has scope `final-candidate`, route `attested-trusted-exports`, `sandbox_enabled = false`, `complete = true`, `failure = null`, and exactly `16` cases. The 96 actual kernel events below all have exit code 0; each event is a raw receipt under `local/final-verification/final-1794772923/checks/<case>/events/`, and the listed digest is its full SHA-256.

| case | six successful actual events (tool, raw receipt, SHA-256) |
| --- | --- |
| comparator | leanchecker-paranoid `2328980.event.json` `c924c5372299f460663522f7b1405fe4e38948850836cd1a059ed65937e9e846`<br>lean4lean `2330892.event.json` `03bba6cd5ce56d651755a08c03b055a00e062050d99d340722170966f38058e6`<br>nanoda_bin `2332234.event.json` `42db40593fd8c8fd580a2ffc10ad99146b15c2d1bd4c22b756334e29d77a1a40`<br>con-leche `2332378.event.json` `206d50be6f2f1ee462a0b00914fb6255627789ba61fd54e43357bbe765f58370`<br>con-ron `2333144.event.json` `ead7d8cf8ca3537a66af54d1f2ff2a07112493920697c5828619aae5634a138b`<br>leanchecker `2333858.event.json` `bda988e0bf23268e921d7f095fa6bc279696fffaf181a624683c2c5cd21d5b3d` |
| targets | leanchecker-paranoid `2338336.event.json` `1747be0daec433536acbf88a7606d0f91aacd7f3e1269b6de0d9dfb5b2a151b8`<br>lean4lean `2340250.event.json` `6aa4084867aadc209549262a2e94d9ac62577ce388047d46b6940fb82727958b`<br>nanoda_bin `2342457.event.json` `b47cdfd36263bcdf753a12cdb4559d4870fbe556c752524a2992436f172b94d8`<br>con-leche `2342991.event.json` `cd5bf6f00c9787e7ed215228c419bacfef71411abaa7ab8cb6f8059e1ef6f570`<br>con-ron `2343935.event.json` `a7b9beb56b1df505637c2329cae56bf9ee9f1bdc883b0edee9af3fb5defa6a84`<br>leanchecker `2344341.event.json` `674b36809deb2e64a1b2ed2df8682918fc79509ffe456f7443e8acd60aa2b547` |
| module-0000 | leanchecker-paranoid `2352908.event.json` `1987c55a9c9e96a2bcc57c324d4b05195578cb3817ba4b94d3ed00d7c0d1817b`<br>lean4lean `2352915.event.json` `c51489fd8a379bd0456ddfee711eacc3122d6f019f53fe975e189c813db84352`<br>nanoda_bin `2352963.event.json` `2a950b129410a7f15b5e1a579ef81cc048392fef452665a7030c7c67265f85c5`<br>con-leche `2352984.event.json` `ee8a23e810e7cd19106ce76df5c15550c763f2ccc17ecf4bad40b95286d22948`<br>con-ron `2353072.event.json` `dc41b6facf085d7c48759a1de83d16bb8aa14848698d43112e6388bd44eda15c`<br>leanchecker `2353110.event.json` `a7ac7f25fa4c121276252eb3e7902edefdf56e5695e1b2d85268c9971c049e50` |
| module-0001 | leanchecker-paranoid `2356358.event.json` `a2f44cf313d2ab039753ade4fd806f0bac99f60a0a22f5ece417116a846f3d35`<br>lean4lean `2356396.event.json` `0053e027228e460d1011338b339ddac44527e4143cb257b1048bc2d162791d51`<br>nanoda_bin `2356421.event.json` `30e0ea5a874d31ad4ff571c582d005e634cf31e05938e24eec2a0b6a83eab3a1`<br>con-leche `2356432.event.json` `038ab8bd4d81030ce5f573bb3665f744f393c3df0563113d9ad80baedc5d960e`<br>con-ron `2356550.event.json` `971ab1e49dbd36ff03f04a39859f9ce2a166238c0cdb6eab7616383839d4885f`<br>leanchecker `2356605.event.json` `4ced1c1cbef5d422e4d32919c9fb572b2ca8b0950ae7b1b122b6bf42773037ea` |
| module-0002 | leanchecker-paranoid `2359627.event.json` `cf53994423c656b759bdaee889cdde2d986656c9d78e9ced91236c43a163885c`<br>lean4lean `2359758.event.json` `763be822594f467bf97b72287d6e1af827eafd2c2bd6f4816d099e84d222b90b`<br>nanoda_bin `2359891.event.json` `84973300521e771ce665cf6b746b09c004c910528a761a88282fa77da5346b21`<br>con-leche `2359916.event.json` `25cccc66a22be913ea8f6c1252f9ef488790362887cc98c86f26e5ee8128fc66`<br>con-ron `2360064.event.json` `cc95a4994258cf39aac27b510e0b6d41095a14b5afff7502be0cc3f6eef2930b`<br>leanchecker `2360126.event.json` `5a0204684e3fed38e5423653d84c90aa9211f99cf37d60eec9dac85ae23b90c3` |
| module-0003 | leanchecker-paranoid `2362481.event.json` `30d88a361134da2fb96a92f3a66a0d853f627404a494ffbe7be2fa4030112a05`<br>lean4lean `2362521.event.json` `a60ed44f8cfc23982ec7b1e14323365c0562a76bd43602606e0b4968921d3a64`<br>nanoda_bin `2362558.event.json` `c1150fdb506a4679d95bcf5dc34c227da7334bd32f174491ac9299a70630c78c`<br>con-leche `2362598.event.json` `32f7278cf33c0ad96a6586a39fb7f4b752b08cd7600a52f55a423bb498894dd2`<br>con-ron `2362707.event.json` `08be2c27cd30d5820d06595c95443ee03ed3e0d607ca1a38e2cecb36ce60c34f`<br>leanchecker `2362720.event.json` `38f7a76bfba47a6a084dfe742eabc379fce5c142d7c69bd0f1a1d0a662510a59` |
| module-0004 | leanchecker-paranoid `2365063.event.json` `cdbb3375b05ded8c7a1782329f2bfcf577f8caee94dcef4c5ed53c29d0b2c6f6`<br>lean4lean `2365146.event.json` `95be7f8abf69beb4a467fb2e29efb7207c1fd9d95fe476aa10b951dbdbe13e04`<br>nanoda_bin `2365174.event.json` `fc7c51a3b5bdc73ed443cd942d3582796ace7ee16af12d284d4482eb374cc90e`<br>con-leche `2365243.event.json` `5e11d27e9c36a1295292eb9d24358aedd09970072e14a3c7808cf3743425c0ad`<br>con-ron `2365300.event.json` `7736ffca3991ecb023dfc7f0e3ef333a44892078086b0b245a32e6e82d8a1660`<br>leanchecker `2365333.event.json` `f744d700be0d99e24b90cd7f90400aeae491f29a037dd1fccad13e37a03eb004` |
| module-0005 | leanchecker-paranoid `2367907.event.json` `36abfbb9739154aa5b99ac0a41812b06a17e63ec2a942e4e877a9390c7fa1972`<br>lean4lean `2367989.event.json` `78069adcac696496735cb1b48f3acc1389d270bda72d1cef06d5a4c9c5a1c9c5`<br>nanoda_bin `2368049.event.json` `4ebb3e7fe8c5b939940f7213dbd6545998d441f3eaf35b10da4a79cdf9aa3a06`<br>con-leche `2368056.event.json` `16a6055e2277d46b5a22d67c270d4a07ae31c213cde12325e1bc77fd16e865a0`<br>con-ron `2368154.event.json` `9668cc1b0cc57366a1f31089fd676d7e06ee43746048ba29f415b281ef817d44`<br>leanchecker `2368191.event.json` `5e7bd27fdfba0dce2ba83207cf110d09f0c38b4ff4950da260043a26d5c98319` |
| module-0006 | leanchecker-paranoid `2370548.event.json` `31068206929277dd45ce36a6be2f6ff69af771f6bfab0ebf40a61f4dbd444194`<br>lean4lean `2370635.event.json` `994a6d056d504b5876163f9026570666c634dcfd59ad5cc5c89e873ed03ad343`<br>nanoda_bin `2370726.event.json` `ac8272c61ed0e1794d501db1b1fe42ec78a6ec39869944af5a43adf82896799f`<br>con-leche `2370737.event.json` `023c1b2c605b83b683eea71a129673f532e155a38a922e907288ea7017aea3b2`<br>con-ron `2370830.event.json` `b4e4585ca14bb5b4e99bec560a4fd7d2e130e4a3f5426572a247a0623caab807`<br>leanchecker `2370854.event.json` `f3b12aa965bcd159b52a57f15137fbec51ecd9420f29ddfa106fb2d8cc34a8e6` |
| module-0007 | leanchecker-paranoid `2373953.event.json` `c471c3f47b75ffce219e8f2ddc04dd299cb4dd1f29f2f60343a26bf2b45a1970`<br>lean4lean `2373974.event.json` `c0da45bde2ea2dde50b71d155787d217e8ebeef15dca646e4a705fd24b267a2c`<br>nanoda_bin `2373999.event.json` `6080a6411a9710fbe71f6e00c2733c3f3cf207c3957bc2b628095a641f74f2eb`<br>con-leche `2374012.event.json` `d0d1cb321367d501417c59394c1453dd85db135850d39a1cab7f2e6047c0b863`<br>con-ron `2374034.event.json` `027478a88711d91dafed26c5345e0a9ae018ae92e47a01e7f50cd68cef86a5f5`<br>leanchecker `2374052.event.json` `44acd494ff53e5fa7b3b82e7bb1cc60ab118182a0775fb4e2f14af48f6b4b8ac` |
| module-0008 | leanchecker-paranoid `2377326.event.json` `b6365cf183c5d1a2cc59983b3b966d3b5d447de1db9ff05f331020db68bff98e`<br>lean4lean `2377458.event.json` `0bcea5aa6db64c28fbb208631498ec31a558607d2074431ad220e8b0a3a31de2`<br>nanoda_bin `2377506.event.json` `44af5ac96641e2b75119c541a106d173863b9e917d2dbbe7647874ed715dfda0`<br>con-leche `2377515.event.json` `7653ff84f43762efe0bca386ef06220d787cc6a912e2f9927168795a54dd3fbe`<br>con-ron `2377560.event.json` `0daec38bf9100312be5d58492263728b470c1ea4d0ad84fffb929ffc4339b00e`<br>leanchecker `2377583.event.json` `c957e3b08227916be4e775ab0177ea0db75ed676cf3e84a8455973e002833f8e` |
| module-0009 | leanchecker-paranoid `2380287.event.json` `949bbb5dbbcf866471333cc06f33710c16770ab78744d5ad1b324865229e6d2a`<br>lean4lean `2380319.event.json` `f2b473ea52309a07ab375940db36ed10b5faf503c2e37a8f1a349f77821f617b`<br>nanoda_bin `2380333.event.json` `9ee2d79c3a40b1e2eb17434b04dd769e05d09f14c12514d92aa2254227f12491`<br>con-leche `2380339.event.json` `36adb150ea03937d39bba9a53d83201952d6dda850664bd3bb62780c919abb9c`<br>con-ron `2380365.event.json` `8e3ab466de8247de722b40d8d9123b0da904b6c4cdef0836dfadf54e851ecfcc`<br>leanchecker `2380374.event.json` `f0dc5cde3303ff8a536ca7666949053a57a922ee3d2ff52ecbaa29ae79510550` |
| module-0010 | leanchecker-paranoid `2384588.event.json` `623a7600caf7028c42e1267f2cec95504d7001b0b9ecd4f1d05809f962a3be34`<br>lean4lean `2384660.event.json` `bcce0cbcec6ca417e4b149cd1a8528e90f0ae20025a783ffc8dddc68724d39b5`<br>nanoda_bin `2384730.event.json` `b804960570e49af8559735bb4c37fd4a8e90eddca3f6b11f290c9af6428cee9a`<br>con-leche `2384758.event.json` `08e4275d14e14e619fe4eaa4bdceea1add351d9855ed7977bccf4aae208eacae`<br>con-ron `2384793.event.json` `7ef4420776cd2062cbb56a18338564e0d78fbecfcc49b8802b4dfa172a70cfe5`<br>leanchecker `2384822.event.json` `3b51426231ab16490e6f3c9131c829acd26b34733f20efd13d7d92c6594bd477` |
| module-0011 | leanchecker-paranoid `2386928.event.json` `919f576f0bca72f4ab317622f975dcedb512bb1b1d8b442daea8f324a8c26aaf`<br>lean4lean `2387073.event.json` `501c3c8517499ea67571b5bcfcbb2d31454335c812d68585146d0913eccc0ed3`<br>nanoda_bin `2387136.event.json` `5a9882cc42fa818833de76be0e3bd0f5290c36ada1f2dc0982156c7b0af510ca`<br>con-leche `2387155.event.json` `3f231e9723bfcceb66b758d9b1aeba9a197d6c263b5cec0fa134c8cb2325ae46`<br>con-ron `2387185.event.json` `473279b6def9b16bfe8c52434f3cff983100748cfd295bc605eed265dc997131`<br>leanchecker `2387199.event.json` `8650cbdf9b390e16aff73e8f9525f8e8f33115216335fe0a2ef47481a9246a13` |
| module-0012 | leanchecker-paranoid `2388657.event.json` `cbbeb81d061b4bfb645ab8cfe14c2ef180f3554b0f164245a77d5f0c8a1238d9`<br>lean4lean `2388744.event.json` `524fb9a5d34d37143ebaa975ca80ad9163d64c536153033b082ac06608e30323`<br>nanoda_bin `2388911.event.json` `434ac2a188257964bdc681a98564c9c88e32dae280aa6377d02e206a5e87129d`<br>con-leche `2388937.event.json` `2df9fa5e19899cc1486e6a65da886b326aa7aa9cda20640f8f039e6cdeec5515`<br>con-ron `2388989.event.json` `3b516bd75f8e762c0a0a1c46f810ec78c3a37b1e32d624b9ba044f14ac852fd9`<br>leanchecker `2388996.event.json` `edc939da95973388edc55ef2b870f282ed31fad39d7893f4845c5b1140507441` |
| module-0013 | leanchecker-paranoid `2391067.event.json` `46037d602de55053085b950f0824b996c582a60ad51de01f7d3abeeeb5fce899`<br>lean4lean `2391083.event.json` `5ef832072b213a024f40898165dd3c6ccae876c15c81785c2a192b6a3ae0135f`<br>nanoda_bin `2391127.event.json` `51dd9bef641f4e69afe7d5a5aab09738e56a9f0bdce50e3be15f73a44924053b`<br>con-leche `2391133.event.json` `1a5aed37c9f2fa1d2c90a5c0d0fef2e65d4e7adb92bdf8941323fa5bd3c56341`<br>con-ron `2391145.event.json` `a128e9944f85a7e96f440ac502645759a21cc5174895562426aab8fea9464860`<br>leanchecker `2391153.event.json` `7a4b3b88ee0d7c7b18dbbe0fbb36632013fe826fa6b8a860ef7b7f94f4f179e3` |

Every case command receipt is `checks/<case>/core.command.json`; its embedded stdout/stderr paths and hashes match the raw streams, and each case has the six exact kernel labels: leanchecker-paranoid, lean4lean, nanoda_bin, con-leche, con-ron, leanchecker. All 16 command receipts and all 96 events recorded `/sheafexp.slice/`, `LEAN_NUM_THREADS = 2`, `child_acquires_slot = false`, the pinned checker binary digest, and exit 0. All six checker streams retained the required `WARNING: Sandbox disabled, this run is not trustworthy.`.

The 16 nanoda events all record the exact permitted axioms `[propext, Classical.choice, Quot.sound]`, `unpermitted_axiom_hard_error = false`, and effective `num_threads = 2`. Every con-leche and con-ron event records `--jobs=2`. The all-six requirement was therefore satisfied for Comparator, targets, and every retained cohort.

## Resource and trust limitations

The approved local resource policy was preserved: worker/compiler children inherited `sheafexp.slice`, the configured CPU/NUMA/memory limits, installed child compile gates, and two-thread checker policy. No global free/top/load inspection, Mathlib rebuild, native helper rebuild, source retirement, guard relaxation, receipt rewriting, or historical-run modification was performed. Stable/adaptive runtime counts were left to the installed governor.

The explicit `--inadvisably-no-sandbox` flag was used by every actual Comparator/cohort command, and the sandbox-disabled warning was retained in every checker stream. This verification trusts the attested local exporter/checker processes and their pinned inputs. It does not claim adversarial-code isolation. The prior runs `final-1794765482`, `final-1794767522`, and failed `final-1794769322` remain immutable historical evidence.

No shared Lean, DAG, review, contract, policy, approval, configuration, tool, registry, or ledger bytes were changed by this worker. The only delivery payload is this report. Main should independently verify the listed hashes and decide completion against both parts of `GOAL.md`.
