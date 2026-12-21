# Verification summary (release copy)

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`) in the 18 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 18/18 |
| Compiler output (errors or warnings) of the 17 library modules | none |
| `#print axioms` lines equal to `depends on axioms: [propext, Classical.choice, Quot.sound]` | 97/97 |
| Lean files whose SHA-256 equals the hash recorded by the build | 18/18 |
| Internal paths or host names anywhere in the release | 0 |

## Lean sources (7459 lines)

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
| `lean/TensorRanksII/OrderD.lean` | 144 | `9cf844708f9a021b8addc5f3be961b0771efe13be594c3cec99d195f3bb78e04` |
| `lean/TensorRanksII/OrderDCount.lean` | 638 | `a381c826033b3775b1c0f961b34e2a1eebf508f4ba8deebe858a2d6bd2c7d56a` |
| `lean/TensorRanksII/OrderDFF.lean` | 476 | `31f658fd85e9c987dac34fe600e85b3976e1bfd44dd3a245fd5cde2ee5a0ff3e` |
| `lean/TensorRanksII/OrderDGen.lean` | 226 | `af7181e3805adaf779457842a7bcb00cc15a3e76867b5472b6c1713fbbcbc04d` |
| `lean/TensorRanksII/Prop22.lean` | 259 | `a08a2e324fa7688af480f8837e555a3094e76bc6ca03e8524e7f480a4f0a2276` |
| `lean/TensorRanksII/Theorem12.lean` | 586 | `c7c4fdc879773a2f8e7f5c66f343004a4c0ae14430d8c6a59288f9f61bb72c2d` |
| `lean/TensorRanksII/Thm11Sharp.lean` | 368 | `48c09e44af5529816a088681f465c586b9cfa9a44784efa19de833be94a43f0a` |
| `lean/TensorRanksII/Weighted.lean` | 558 | `ab9aabfa390aa0ef7dc066caa422902d78b772141af60bcb58d2839dd0da594a` |
| `lean/TensorRanksIICheck/AxTensorRanksII.lean` | 160 | `86f808c06b18828eb519f89244cf3281a2a5f36cf1eb66b5031b44cbf3349b98` |

`audits/*.md` and `build_final/` are redacted copies (absolute paths made package-relative, build host
and internal build identifiers removed). The Lean sources, `LICENSE` files, `lakefile.toml` and
`lean-toolchain` are byte-identical to the internal record; the source hashes recorded by the build
are unchanged.
