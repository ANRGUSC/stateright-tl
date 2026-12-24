# Stateright-TL and Lasso differential experiment

Run `bash integration/lasso/run.sh` from the root of a clean committed checkout on Linux with Git, Rust, Python 3, GNU time, timeout and elan. The script builds pinned Lasso and Malachite in temporary directories. It uses git archive HEAD for the Rust sources. Results go into results/. This experiment leaves the normal build and public API untouched.

Each model runs once per configuration in TLC mode. The adapter retains every initial state and every edge, including the implicit stutter. Each row after the initial IDs starts with p + 2q and lists destination IDs encoded as 2*target + taken. Stuttering never counts as a taken action. The Lean reader reconstructs enabledness by checking whether any edge in the row is marked taken.

| Model | Variants | p | q | Fair action class |
|---|---|---|---|---|
| Heartbeat | partitions off/on | up | missed = 0 | Heartbeat |
| Leader | defer off/on | decided | settled | Accept |
| Malachite | rounds 1/5, adversary budget 2/4 | some decided | all decided | honest steps |

Malachite large uses the existing L-relay-none configuration. Its result concerns that bounded driver model only.

Property IDs 0 through 8 are F p, G p, GF q, FG q, G(q → F p), q U p, X q, G(p → X p), F(p ∧ q). Fairness ID 0 is unrestricted. ID 1 requires FG enabled → GF taken. ID 2 requires GF enabled → GF taken. Rust uses native fairness. Lean checks the implication from the corresponding assumption to the property.

Each CSV row pairs V (verified) or X (counterexample). Missing answers, mismatched state counts and disagreements fail the run. Examine the raw logs for interrupted cases. Check times are single observations in nanoseconds excluding graph preparation. Peak RSS in KiB includes graph construction and export on the Rust side and parsing on the Lean side. These are process measurements, unsuitable for isolating checker memory. The experiments compare verdicts only. Neither translation correctness nor witness correspondence follows from agreement.

## First completed run

[GitHub Actions 51516083849](https://github.com/ANRGUSC/stateright-tl/actions/runs/51516083849) at b22472b3. All 162 verdicts agreed across 54 base cases with three fairness settings each. There were 54 verified and 108 violated results. Times sum 27 queries per row.

| Model | States | Verified | Rust ms | Lasso ms | Rust KiB | Lasso KiB |
|---|---:|---:|---:|---:|---:|---:|
| heartbeat0 | 2 | 20 | 0.158 | 1.418 | 7616 | 72876 |
| heartbeat1 | 5 | 14 | 0.257 | 1.528 | 7492 | 72948 |
| leader0 | 16 | 0 | 0.612 | 1.836 | 7600 | 74012 |
| leader1 | 16 | 0 | 0.549 | 1.605 | 7548 | 73256 |
| malachite-small | 10136 | 14 | 155.725 | 328.585 | 21472 | 79280 |
| malachite-large | 694774 | 6 | 19943.405 | 13953.333 | 1299772 | 372532 |

On large Malachite the six verified queries took 2.99 s in Rust and 8.30 s in Lasso. The 21 violations took 16.96 s and 5.66 s respectively. The mix of properties matters. The single-action leader fairness assumption leaves all queries violated. No query distinguished weak from strong fairness in this sample. Add a recurrent but intermittently enabled action control before interpreting fairness coverage broadly.

On small Malachite, F some_decided failed unrestricted and held with either fairness assumption. On large Malachite it failed under all three settings. Both the rounds and adversary budget change together, so this comparison cannot isolate the cause.

## Raw paired measurements

```csv
model,states,property,fairness,rust,lasso,rust_ns,lasso_ns
heartbeat0,2,0,0,V,V,25034,127125
heartbeat0,2,0,1,V,V,9077,43868
heartbeat0,2,0,2,V,V,4869,20769
heartbeat0,2,1,0,V,V,4433,85004
heartbeat0,2,1,1,V,V,3865,37286
heartbeat0,2,1,2,V,V,2991,29757
heartbeat0,2,2,0,X,X,8625,76552
heartbeat0,2,2,1,V,V,6830,44338
heartbeat0,2,2,2,V,V,5029,44150
heartbeat0,2,3,0,X,X,6661,73242
heartbeat0,2,3,1,X,X,8566,113243
heartbeat0,2,3,2,X,X,6378,81911
heartbeat0,2,4,0,V,V,3822,54672
heartbeat0,2,4,1,V,V,4561,45939
heartbeat0,2,4,2,V,V,4275,43186
heartbeat0,2,5,0,V,V,2549,32337
heartbeat0,2,5,1,V,V,3240,30205
heartbeat0,2,5,2,V,V,2952,27399
heartbeat0,2,6,0,X,X,5546,53822
heartbeat0,2,6,1,X,X,7253,63669
heartbeat0,2,6,2,X,X,5470,83014
heartbeat0,2,7,0,V,V,5133,48596
heartbeat0,2,7,1,V,V,5634,44892
heartbeat0,2,7,2,V,V,4932,39714
heartbeat0,2,8,0,V,V,2774,27079
heartbeat0,2,8,1,V,V,3463,23871
heartbeat0,2,8,2,V,V,3682,22649
heartbeat1,5,0,0,V,V,22775,88472
heartbeat1,5,0,1,V,V,12336,33911
heartbeat1,5,0,2,V,V,4600,16997
heartbeat1,5,1,0,X,X,12881,81907
heartbeat1,5,1,1,X,X,12006,75527
heartbeat1,5,1,2,X,X,11143,60121
heartbeat1,5,2,0,X,X,11836,80721
heartbeat1,5,2,1,V,V,12394,72022
heartbeat1,5,2,2,V,V,10405,78376
heartbeat1,5,3,0,X,X,13109,73195
heartbeat1,5,3,1,X,X,14531,114240
heartbeat1,5,3,2,X,X,12583,83895
heartbeat1,5,4,0,V,V,5913,50730
heartbeat1,5,4,1,V,V,6900,43611
heartbeat1,5,4,2,V,V,6777,37066
heartbeat1,5,5,0,V,V,3171,25796
heartbeat1,5,5,1,V,V,4193,41538
heartbeat1,5,5,2,V,V,3958,23760
heartbeat1,5,6,0,X,X,8600,53830
heartbeat1,5,6,1,X,X,8641,59987
heartbeat1,5,6,2,X,X,7979,50091
heartbeat1,5,7,0,X,X,13988,67303
heartbeat1,5,7,1,X,X,12452,81717
heartbeat1,5,7,2,X,X,11625,71522
heartbeat1,5,8,0,V,V,3322,23900
heartbeat1,5,8,1,V,V,4306,20089
heartbeat1,5,8,2,V,V,4254,17670
leader0,16,0,0,X,X,35206,125005
leader0,16,0,1,X,X,18770,62120
leader0,16,0,2,X,X,14871,35172
leader0,16,1,0,X,X,26659,62601
leader0,16,1,1,X,X,43559,61301
leader0,16,1,2,X,X,25080,53181
leader0,16,2,0,X,X,25852,76739
leader0,16,2,1,X,X,24961,95645
leader0,16,2,2,X,X,24547,79659
leader0,16,3,0,X,X,27004,68896
leader0,16,3,1,X,X,29215,130790
leader0,16,3,2,X,X,28205,136870
leader0,16,4,0,X,X,18907,69769
leader0,16,4,1,X,X,20172,65848
leader0,16,4,2,X,X,18643,54219
leader0,16,5,0,X,X,21022,44423
leader0,16,5,1,X,X,21031,51896
leader0,16,5,2,X,X,18839,45208
leader0,16,6,0,X,X,14105,42048
leader0,16,6,1,X,X,16071,53477
leader0,16,6,2,X,X,14770,49689
leader0,16,7,0,X,X,26247,70713
leader0,16,7,1,X,X,27289,75914
leader0,16,7,2,X,X,26026,84074
leader0,16,8,0,X,X,14342,56536
leader0,16,8,1,X,X,16157,49829
leader0,16,8,2,X,X,14657,34649
leader1,16,0,0,X,X,38198,107537
leader1,16,0,1,X,X,17825,59376
leader1,16,0,2,X,X,12644,30746
leader1,16,1,0,X,X,23719,58647
leader1,16,1,1,X,X,23729,55178
leader1,16,1,2,X,X,21526,46625
leader1,16,2,0,X,X,21517,102907
leader1,16,2,1,X,X,23719,93267
leader1,16,2,2,X,X,21183,75862
leader1,16,3,0,X,X,25681,65571
leader1,16,3,1,X,X,26502,107911
leader1,16,3,2,X,X,24515,96613
leader1,16,4,0,X,X,16853,66846
leader1,16,4,1,X,X,16732,56827
leader1,16,4,2,X,X,15708,46026
leader1,16,5,0,X,X,19390,38158
leader1,16,5,1,X,X,19778,44281
leader1,16,5,2,X,X,17481,39996
leader1,16,6,0,X,X,12926,39035
leader1,16,6,1,X,X,14964,52364
leader1,16,6,2,X,X,12767,40659
leader1,16,7,0,X,X,22485,65113
leader1,16,7,1,X,X,22620,59377
leader1,16,7,2,X,X,20446,53990
leader1,16,8,0,X,X,25151,35319
leader1,16,8,1,X,X,17108,36642
leader1,16,8,2,X,X,13387,29890
malachite-small,10136,0,0,X,X,4661744,175583
malachite-small,10136,0,1,V,V,4471911,18816811
malachite-small,10136,0,2,V,V,4454868,31173781
malachite-small,10136,1,0,X,X,7913106,143817
malachite-small,10136,1,1,X,X,8022766,129491
malachite-small,10136,1,2,X,X,7628981,102034
malachite-small,10136,2,0,X,X,6942163,114269
malachite-small,10136,2,1,V,V,8139984,20597062
malachite-small,10136,2,2,V,V,8289685,35401701
malachite-small,10136,3,0,X,X,7959452,188338
malachite-small,10136,3,1,V,V,9131642,21774321
malachite-small,10136,3,2,V,V,9090808,37951004
malachite-small,10136,4,0,V,V,3402943,12230433
malachite-small,10136,4,1,V,V,4033826,16687542
malachite-small,10136,4,2,V,V,4255597,15148349
malachite-small,10136,5,0,X,X,6640125,136417
malachite-small,10136,5,1,X,X,7422177,137951
malachite-small,10136,5,2,X,X,7258072,98534
malachite-small,10136,6,0,X,X,2773515,83649
malachite-small,10136,6,1,X,X,3471562,108031
malachite-small,10136,6,2,X,X,3376572,90317
malachite-small,10136,7,0,V,V,3510064,13011113
malachite-small,10136,7,1,V,V,4388976,17932760
malachite-small,10136,7,2,V,V,4322452,16250506
malachite-small,10136,8,0,X,X,3896658,168433
malachite-small,10136,8,1,V,V,5105955,27009954
malachite-small,10136,8,2,V,V,5158931,42922999
malachite-large,694774,0,0,X,X,499453056,195415
malachite-large,694774,0,1,X,X,541935362,577725532
malachite-large,694774,0,2,X,X,580490860,617219737
malachite-large,694774,1,0,X,X,994355261,221980
malachite-large,694774,1,1,X,X,1016615093,144688
malachite-large,694774,1,2,X,X,1003029651,106060
malachite-large,694774,2,0,X,X,941569628,115959
malachite-large,694774,2,1,X,X,1047985207,645492796
malachite-large,694774,2,2,X,X,1049535215,675517613
malachite-large,694774,3,0,X,X,1005821872,236004
malachite-large,694774,3,1,X,X,1177828070,676437555
malachite-large,694774,3,2,X,X,1149863052,733930135
malachite-large,694774,4,0,V,V,420871705,1148095158
malachite-large,694774,4,1,V,V,509319235,1483856238
malachite-large,694774,4,2,V,V,510063769,1378877623
malachite-large,694774,5,0,X,X,923625456,213797
malachite-large,694774,5,1,X,X,1031081004,140227
malachite-large,694774,5,2,X,X,1016721909,121716
malachite-large,694774,6,0,X,X,333944780,88771
malachite-large,694774,6,1,X,X,408451249,114150
malachite-large,694774,6,2,X,X,412040059,95233
malachite-large,694774,7,0,V,V,449207139,1239473487
malachite-large,694774,7,1,V,V,541622601,1587626942
malachite-large,694774,7,2,V,V,554700986,1459114424
malachite-large,694774,8,0,X,X,540454654,269962
malachite-large,694774,8,1,X,X,644684791,841236921
malachite-large,694774,8,2,X,X,638133190,886664439
```
