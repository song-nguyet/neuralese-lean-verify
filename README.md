# Neuralese Lean 4 Verification Suite

Bộ mô hình hóa toán học bằng **Lean 4** cho lõi đại số của các repository
Neuralese `@song-nguyet`. Bản kiểm toán 2026-12-31 chạy trên Lean
**4.39.0-pre** stage1 build từ source (`~/projects/lean4/build/release/stage1`).

- **397 định lý model công khai** trong 15 module repo (+ 10 lemma `Basic`, tổng 407 theorem/lemma công khai), **0 `sorry`**,
  **0 axiom tự thêm**, **0 axiom `decide +native`**.
- Mọi kiểm tra số học dùng `decide +kernel` (kernel-checked, không tin compiler).
- `AuditMain.lean` đọc dữ liệu private của từng module và kiểm tra **toàn bộ**
  phụ thuộc axiom bắc cầu của 397 khai báo model: chỉ có `propext`,
  `Classical.choice`, `Quot.sound`.

## Chạy kiểm toán

```sh
cd ~/projects/neuralese-lean-verify
./verify.sh
```

`verify.sh`:
1. Chạy unit test cho gate kiểm toán (`tests/`).
2. `scripts/check_source.py` — fail nếu có `sorry`, `axiom` tự khai báo,
   `decide +native`, `unsafe`, `@[implemented_by]`, `@[extern]`.
3. Build toàn bộ model vào `.lake/audit-stage1/build` và chạy `AuditMain`.
4. Kiểm tra danh sách khai báo khớp danh sách rút từ source, không thiếu/thừa/
   trùng, và xuất `.lake/audit-stage1/summary.json`.

Có thể chọn toolchain: `LEAN_BIN=/path/to/lean/bin ./verify.sh`.

## Phạm vi và kết quả kiểm toán

Báo cáo chi tiết theo từng repo, commit SHA, phát hiện và giới hạn:
**[AUDIT.md](AUDIT.md)**. Mức độ tương đương code thật ↔ model Lean và lộ trình giải tích liên tục:
**[EQUIVALENCE.md](EQUIVALENCE.md)**.

Tóm tắt:

| Repository | Module | Định lý | Kết quả mô hình Lean | Điểm chưa được chứng minh |
|---|---|---:|---|---|
| `neuralese-stego-sspj` | `SSPJ.lean` | 53 | Projector 2-D, **PS/QS linearity under add/smul**, SSPJ giữ `V_∥`, bất biến mọi hop, triệt tail | Định nghĩa `sspj` đã "bake in" bảo toàn principal; không chứng minh Gram-SVD/RFFT/high-D hay kết quả KL/thực nghiệm |
| `axiom-latentshark` | `AxiomShark.lean` | 13 | Chứng thư `eq_sym/trans`, SSPJ 1/2/n-hop, **subset projector add/smul và zero-firewall tail-kill** | Không kiểm chứng parser/kernel De Bruijn của ProofForge thật; đã có bản tổng quát `Fin n` |
| `holoneuralese` | `HoloNeuralese.lean` | 31 | Tích chập vòng `C₄`; shift/unbind chính xác; shift danh sách hữu tỉ mọi độ dài: nghịch đảo, đẳng cự, đơn ánh và tương đương shift `C₄`; rotation 2×2: bảo toàn inner product, identity, det = 1, linearity theo scale; **conv4 zero/bilinear và normSq4 nonneg** | `unbind_exact_abstract` giả định có nghịch đảo; chưa chứng minh RFFT/HRR 1024-D, consensus, crypto, MCP |
| `category-topos-neuralese` | `CategoryTopos.lean` | 23 | Đúng 9 sieve, 729/729 Heyting adjunction, 7 EM failures, Glivenko, **đầy đủ LT top/idempotent/meet/monotone**; bitmask refinement cho `imp`, `neg`, `subsetB`, `meet`, `join`, `top`, `j = ¬¬` | Không gồm Kan horn/π₂, monoidal numerical |
| `sheaf-neuralese` | `SheafCohomology.lean` | 21 | Triangle vô hướng: `δ₁δ₀=0`, `H⁰` hằng, **`δ₀`/`δ₁` linear + `dotE` symmetric/additive/PSD + coexact adjunction**, exact/coexact ±, `d1(coexact φ)=3φ`, `dotE(coexact φ, coexact ψ)=3φψ`, coexact injective, **Hodge decomposition tường minh** `y=e+c` và bảo toàn năng lượng, holonomy 90° | Không chứng minh sheaf `O(d)`/đồ thị tổng quát, pseudoinverse/rank/Betti |
| `yang-mills-rg-neuralese` | `YangMillsRG.lean` | 23 | Ma trận 3×3: cyclic trace, gauge invariance của Wilson plaquette, `SO(2)` xy rotation, **transpose/inverse, right orthogonality, inner product**, **matrix additive/trace linearity**, pair-sum bảo toàn | Không gồm full SO(3) Rodrigues, gradient flow, RG 5-octave thật, kết quả annealing 99.99% |
| `quantum-fisher-neuralese` | `QuantumFisher.lean` | 27 | Đại số `a+b√2`: **ring laws comm/assoc/one/distrib/zero/neg cho `qadd`/`qmul`**, CHSH chính xác **`2√2`**, dephasing rời rạc **`√2`** (bình phương 2<4), giữ trace/ZZ, coherence 0, idempotent; Hellinger witness | Repo dùng GKSL ODE + RK4; không chứng minh PDE liên tục, QFI/SLD/QCRB, geodesic integration, natural gradient |
| `ads-cft-neuralese` | `AdSCFT.lean` | 21 | Boost Lorentz hữu tỉ bảo toàn Q/Minkowski + **zero boost identity**; Givens 2×2 trực giao 2 phía/tái tạo, **transpose = givens(c,-s)**, **det = 1**, bảo toàn inner product, scale linearity, identity, **det multiplicative/transpose/id**; `64/4=16` | Không chứng minh entropy log Ryu–Takayanagi, strong subadditivity, mạng MERA 64→4 bốn tầng |
| `koopman-neuralese` | `KoopmanMFG.lean` | 18 | Pullback tuyến tính + **composition `K_F K_G = K_{G∘F}`**, EDMD conditional exact linearization, **`it_add` semigroup iteration**, `it_zero`/`it_one`, `pullback_id`, policy chuẩn hóa và **nonneg**, mass 2-cell và **3-cell** | `T(Ψx)=Ψ(Fx)` là giả thiết; không chứng minh fit EDMD/ridge/hồi quy hay Nash exploitability |
| `jko-neuralese` | `JKO.lean` | 16 | Thế bậc hai `kx²/2`: proximal step, tiêu tán năng lượng mọi bước; mass 2-cell và **3-cell**; Gibbs 2-outcome và **3-outcome unit mass + nonneg**; **prox identity khi τ=0 hoặc k=0; V zero/nonneg** | Không có log entropy/Helmholtz thực, double-well Kramers, PDE 1D/2D, Schrödinger bridge/Sinkhorn, W2 |
| `jepa-neuralese` (satellite) | `JEPA.lean` | 42 | Cauchy–Schwarz và dấu bằng trên `Fin n → Rat`; `corrSq = 1` đúng khi hai vector khác 0 và tỉ lệ; least squares và ridge vô hướng: phân rã sai số chính xác, hệ số tối ưu; ridge dương cho nghiệm duy nhất kể cả predictor 0; **`ridgeCorrSq ∈ [0,1]`** cho mọi `λ ≥ 0` (kể cả λ = 0) và **`< 1` khi `λ > 0`**; `dotFin` đối xứng, cộng tính và đồng nhất vô hướng hai phía; `ridgeCorrSq` đối xứng, bất biến khi đổi dấu một vector, và bằng 0 khi covariance bằng 0; **giảm khi tăng ridge λ > 0**; **ridgeCorrSq ≤ corrSq không ridge với λ ≥ 0**; `dotFin` zero laws; `ridgeCorrSq` bất biến khi đổi dấu cả hai vector | Chưa chứng minh Rust f32 Jacobi/whitening/CCA spectral thực tế, transfer tasks hay benchmark 20-seed |
| `neuralese-sdk` | `NeuraleseSDK.lean` | 19 | Layout 52/76B, header `SPEC_V01`, port `keyed_mac64` khớp tag + tamper; **tamper length 52, byteAt out-of-range = 0, mask64 range/idempotent** | Chỉ v0.1; chưa port HMAC-SHA256 v0.2, HKDF/ChaCha20-Poly1305 v0.3, X25519/epoch v0.4, proxy/safetensors/MCP |
| `neuralese-pocket-lab` | `PocketLab.lean` | 23 | X25519 vector RFC 7748 §5.2, DH §6.1, public keys, low-order zero; header `VEC_V02/03/04`; **độ dài vector 76, clampScalar length 32, cswap involution** | Repo tuyên bố 15/15 self-test; mới 4 nhóm crypto/header; thiếu HMAC/HKDF/ChaCha20/Poly1305/AEAD/decrypt/reflection + app Android |
| `universal-cognitive-bus` | `UniversalCognitiveBus.lean` | 16 | `¬¬` sheafify idempotent 32 mask + top; xy-rotation + **full two-angle R_z(α)R_x(β) SO(3)** bảo toàn norm 3-vector, **inner product 3-D, squared distance 3-D, identity, scale linearity, zero preservation và neg linearity**; inner-product 2-D; ratio 16 | Không gồm MERA 64-D, full SO(3) Casimir, checkpoint `K=3`, C15 erasure, NeuraleseBench-v2 |
| `exo-neuralese` (new) | `ExoNeuralese.lean` | 49 | 2-of-3 erasure recovery (Rat additive + **general Nat XOR erasure code**), parity single-bit/8-bit flip detection + **arbitrary-width parity flip theorem** (`parityW_flip_bit`) + **multi-flip radiation theorem** (odd number of flips toggles, even restores), OTP involution (4-bit + general Nat), 4-node & 7-node/5-of-7 quorum intersection + **general threshold quorum theorem** (any two >n/2 subsets intersect), majority-of-3 (finite + symbolic `0/1` theorem), **epoch ratchet** (monotone, idempotent, rejects old, advances newer), **replay-guard seen-set** (`admitPacket`: replay rejected, new marks seen, preserves old, preserves nodup and length grows by 1), **DTN store-and-forward queue** (`enqueue` length, `deliverOne` custody transfer, head preservation, total conservation, delivered length +1), **combined epoch+replay `ingestPacket`** (epoch monotone, advances newer, replay keeps seen, new pair marked), causal-cone partial order (refl/trans/**antisymm**), latency monotonicity, **64B frame byte-offset tiling** (all 9 fields contiguous, ends at 64) | Chỉ là mô hình đại số/hữu hạn + Python reference; chưa có crypto/hardware/consensus đầy đủ |
| (nền tảng) | `Basic.lean` | 10 | Lemma hữu tỉ dùng chung | không phải định lý của repo |

Tổng: **407** theorem/lemma công khai (Basic 10 + 397 định lý model); AuditMain kiểm tra 397 định lý model, bao gồm axiom của các helper được dùng bắc cầu; `neuralese-remediation`
là snapshot sao chép không có mã riêng; `holoneuralese-science` là workbench
benchmark, không có mô hình Lean.

## Giới hạn quan trọng

- Đây là **mô hình toán học rút gọn**, không phải chứng minh refinement/implementation
  equivalence với Rust/Python/JavaScript/WASM/Android.
- Một số định lý gần như tautology theo thiết kế model (ví dụ SSPJ giữ nguyên
  thành phần principal, JKO chỉ thế bậc hai, Holo giả định nghịch đảo).
  `AUDIT.md` ghi rõ từng trường hợp.
- Kết quả thực nghiệm (benchmark, LLM, RMSE, thời gian, accuracy, 15/15 vector,
  TPR/FPR...) **không được Lean xác nhận** và chưa được chạy lại trong audit này.
- Tại thời điểm audit, `jepa-neuralese` và `neuralese-sdk` có sửa đổi working
  tree từ trước, `jko-neuralese` có file untracked; audit không động vào chúng.
- Đã nâng từ 13 repo ban đầu lên đủ 13 core repo + satellite JEPA = 14 module repo.
- Đã chạy thêm functional checks upstream (2026-12-31): Pocket Lab Node `15/15 crypto vectors` và `7/7 academy assets`; SDK Python `test_ntp04_x25519_conformance.py` pass; toàn bộ Rust core tests + CLI verify-all của 9 repo core pass; `holoneuralese` Python 12/12, `neuralese-stego-sspj` Python 5/5; JEPA Rust tests + spectral 4/4 + world 15/15 + CLI + Python 16/16 pass. Chi tiết trong [AUDIT.md](AUDIT.md).
- Đã sửa trong audit 2026-12-31: thêm meet-preservation LT, Hodge decomposition tường minh cho Sheaf triangle, CHSH `√2` chính xác thay cho witness hữu tỉ.

## Đóng góp vào từng repository

Mỗi repo Neuralese đã có thư mục `lean/` riêng chứa module Lean tương ứng,
`Basic.lean`, `lakefile.toml`, `.gitignore` và README hướng dẫn; tất cả đã được
build thành công bằng stage1 4.39.0-pre. Các repo đã push lên `main`:
`ads-cft-neuralese`, `axiom-latentshark`, `category-topos-neuralese`,
`holoneuralese`, `jepa-neuralese`, `jko-neuralese`, `koopman-neuralese`,
`neuralese-pocket-lab`, `neuralese-stego-sspj`, `quantum-fisher-neuralese`,
`sheaf-neuralese`, `yang-mills-rg-neuralese`; `neuralese-sdk` và
`universal-cognitive-bus` được đẩy qua nhánh `lean-verification` do working tree
có thay đổi sẵn trên nhánh `main`.
