# Verification summary (release copy)

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`) in the 34 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 34/34 |
| Compiler output (errors or warnings) of the 32 library and `AllModules` modules | none |
| `#print axioms` lines within `[propext, Classical.choice, Quot.sound]` (exactly these three: 250; a proper subset: 19) | 269/269 |
| Lean files whose SHA-256 equals the hash recorded by the build | 34/34 |
| Internal paths or host names anywhere in the release | 0 |

## Lean sources (11348 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/TensorRanksII/ArcCount.lean` | 389 | `48adfb86fa04c4c7da857b7d9044951525c164729bf94fcca9e93f56406e2e76` |
| `lean/TensorRanksII/ArcCover.lean` | 438 | `dc8d15627b9aa79d844c65add98c8f2bde925f9b3e2e98fb66660212bc4743ac` |
| `lean/TensorRanksII/ArcTensor.lean` | 412 | `3943e817ee93e7214d2d4a69e9e97c82de4cf768c889f56f8bc2808efea1891e` |
| `lean/TensorRanksII/Asym.lean` | 237 | `c87092932ac816a123d655fd7cab21c72f552088679ce984d89439bb9e10c2cb` |
| `lean/TensorRanksII/Cor13.lean` | 329 | `d8492e8e3186ec66810f821437bad5d8b2ad9190340f9cd3fb2166603d498fc7` |
| `lean/TensorRanksII/Cor13b.lean` | 885 | `5344213cd5a6cdde60b0377aa9ee9b144a69ee8fb75927b702e8e5c6df5763b7` |
| `lean/TensorRanksII/Cor13bInfra.lean` | 243 | `6138b53440e3f3d818f7a3adb878c2d85a0e76f62d21045f55a3e04b5fde22b4` |
| `lean/TensorRanksII/DSum.lean` | 483 | `668cbed6552b6cf346a852071dea64ae7caa84e8bd511fdaea8790e88e1f7409` |
| `lean/TensorRanksII/Defs.lean` | 628 | `8cad5f2a709f39bf5027a41b882791b418fce12cd0f77ea467e3962282e8492e` |
| `lean/TensorRanksII/NcrkBlock.lean` | 184 | `87a5b5180816724bcec91a93577bc9a2f32ab340a5f27dc9fa315d9ab7433c47` |
| `lean/TensorRanksII/NcrkDefs.lean` | 173 | `66aaa64770a9b6ec238332aacaf147a738fc2407478df6e17a7e330eea83c427` |
| `lean/TensorRanksII/NcrkDescent.lean` | 192 | `74e3fc3a7d434722c161ecdcbfab3cb2f943dbb0c69a93dddff269786c9f1dca` |
| `lean/TensorRanksII/NcrkG.lean` | 150 | `fe80de33badb5b8aee05637252f5e04c823953c05fd0fd7daea8267a285eae85` |
| `lean/TensorRanksII/NcrkGBound.lean` | 212 | `041679daa5dd6bd5d8269df493b9987b68337414868426b9d506efc2dd8b2694` |
| `lean/TensorRanksII/NcrkLem42.lean` | 296 | `5e845f1bb4e72805094ec3affd7220f1c0ac4a8b64db90456d13870a66cd6b61` |
| `lean/TensorRanksII/NcrkPopcount.lean` | 123 | `1efbe8f2cdaf4e0f8e0f1eeb156ae62bac8c87c43eca0d0492a48aa127ee7108` |
| `lean/TensorRanksII/NcrkRank2.lean` | 443 | `2493a99b0f702043d95562022d6650e32ab8e038a38a2bb69542c5e0d1e9eaa2` |
| `lean/TensorRanksII/NcrkRank2Prim.lean` | 442 | `f6a1c6424908b3466f39e5ce274b286192216cd1bb474e301ab8132fc49e5f32` |
| `lean/TensorRanksII/NcrkRank2Struct.lean` | 295 | `da2b795ebe617254a6faf383d38631fa098ae4b21d5958ba527ec14e47e21d0d` |
| `lean/TensorRanksII/NcrkRec.lean` | 196 | `a4f318c249ccbe3dc8c6c35d29ad48431a5e635a2210c7fd00c5aa931198a62f` |
| `lean/TensorRanksII/NcrkSlice.lean` | 208 | `fbd5e544b4f366ba49b02b51209d548f0a70d8cdd5f0033370eef81730a89452` |
| `lean/TensorRanksII/NcrkTight.lean` | 541 | `edd665418ccafa2836808a0bc00c28068290dcdb8211946895831c370523f018` |
| `lean/TensorRanksII/NcrkTransport.lean` | 201 | `09f9b1e6e2fafd8d28b50f0b77b49bd24c81785c7824f500880b198bc93e0f31` |
| `lean/TensorRanksII/OrderD.lean` | 144 | `9cf844708f9a021b8addc5f3be961b0771efe13be594c3cec99d195f3bb78e04` |
| `lean/TensorRanksII/OrderDCount.lean` | 638 | `a381c826033b3775b1c0f961b34e2a1eebf508f4ba8deebe858a2d6bd2c7d56a` |
| `lean/TensorRanksII/OrderDFF.lean` | 476 | `31f658fd85e9c987dac34fe600e85b3976e1bfd44dd3a245fd5cde2ee5a0ff3e` |
| `lean/TensorRanksII/OrderDGen.lean` | 226 | `af7181e3805adaf779457842a7bcb00cc15a3e76867b5472b6c1713fbbcbc04d` |
| `lean/TensorRanksII/Prop22.lean` | 259 | `a08a2e324fa7688af480f8837e555a3094e76bc6ca03e8524e7f480a4f0a2276` |
| `lean/TensorRanksII/Theorem12.lean` | 586 | `c7c4fdc879773a2f8e7f5c66f343004a4c0ae14430d8c6a59288f9f61bb72c2d` |
| `lean/TensorRanksII/Thm11Sharp.lean` | 368 | `48c09e44af5529816a088681f465c586b9cfa9a44784efa19de833be94a43f0a` |
| `lean/TensorRanksII/Weighted.lean` | 558 | `ab9aabfa390aa0ef7dc066caa422902d78b772141af60bcb58d2839dd0da594a` |
| `lean/TensorRanksIICheck/AllModules.lean` | 38 | `9a39ad018cf7b767e7109416ccbd32af94564aa2071e206df87c1e0b22c73ebb` |
| `lean/TensorRanksIICheck/AxNcrk.lean` | 195 | `704bd650c145a106e150efc7df57309375f953a93731d49db2e0813dfa07cf43` |
| `lean/TensorRanksIICheck/AxTensorRanksII.lean` | 160 | `86f808c06b18828eb519f89244cf3281a2a5f36cf1eb66b5031b44cbf3349b98` |

`audits/*.md` and `build_final/` are redacted copies (absolute paths made package-relative, build host
and internal build identifiers removed). The Lean sources, `LICENSE` files, `lakefile.toml` and
`lean-toolchain` are byte-identical to the internal record; the source hashes recorded by the build
are unchanged.
