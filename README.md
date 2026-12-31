# Neuralese Lean 4 Verification Suite

Bộ mô hình hóa toán học bằng **Lean 4** cho lõi đại số của các repository
Neuralese `@song-nguyet`. Bản kiểm toán 2026-12-31 chạy trên Lean
**4.39.0-pre** stage1 build từ source (`~/projects/lean4/build/release/stage1`).

- **144 định lý/khai báo** trong 15 module (`Basic` + 14 module repo), **0 `sorry`**,
  **0 axiom tự thêm**, **0 axiom `decide +native`**.
- Mọi kiểm tra số học dùng `decide +kernel` (kernel-checked, không tin compiler).
- `AuditMain.lean` đọc dữ liệu private của từng module và kiểm tra **toàn bộ**
  phụ thuộc axiom bắc cầu của 144 khai báo: chỉ có `propext`,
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
**[AUDIT.md](AUDIT.md)**.

Tóm tắt:

| Repository | Module | Định lý | Kết quả mô hình Lean | Điểm chưa được chứng minh |
|---|---|---:|---|---|
| `neuralese-stego-sspj` | `SSPJ.lean` | 20 | Projector 2-D, SSPJ giữ `V_∥`, bất biến mọi hop, triệt tail | Định nghĩa `sspj` đã "bake in" bảo toàn principal; không chứng minh Gram-SVD/RFFT/high-D hay kết quả KL/thực nghiệm |
| `axiom-latentshark` | `AxiomShark.lean` | 7 | Chứng thư `eq_sym/trans`, SSPJ 1/2/n-hop | Không kiểm chứng parser/kernel De Bruijn của ProofForge thật; dùng model SSPJ 2-D |
| `holoneuralese` | `HoloNeuralese.lean` | 14 | Tích chập vòng `C₄`, shift unitary, round-trip, isometry; rotation 2×2 | `unbind_exact_abstract` giả định đã có nghịch đảo; không chứng minh RFFT/HRR 1024-D, consensus, crypto, MCP |
| `category-topos-neuralese` | `CategoryTopos.lean` | 10 | Đúng 9 sieve, 729/729 Heyting adjunction, 7 EM failures, Glivenko, một phần LT | Thiếu axiom meet-preservation của Lawvere–Tierney trong `lawvere_tierney_axioms`; không gồm Kan horn/π₂, monoidal numerical |
| `sheaf-neuralese` | `SheafCohomology.lean` | 7 | Triangle vô hướng: `δ₁δ₀=0`, `H⁰` hằng, exact/coexact ±, Hodge split có điều kiện, holonomy 90° | Không chứng minh sheaf `O(d)` tổng quát, pseudoinverse/rank/Betti, Hodge decomposition được xây dựng thực sự |
| `yang-mills-rg-neuralese` | `YangMillsRG.lean` | 13 | Ma trận 3×3: cyclic trace, gauge invariance của Wilson plaquette, `SO(2)` xy rotation, pair-sum bảo toàn | Không gồm full SO(3) Rodrigues, gradient flow, RG 5-octave thật, kết quả annealing 99.99% |
| `quantum-fisher-neuralese` | `QuantumFisher.lean` | 17 | CHSH hữu tỉ 3-4-5: `14/5>2`; dephase rời rạc: `6/5≤2`, giữ trace/ZZ, idempotent; Hellinger witness | Repo dùng `2√2`/`√2` với GKSL ODE + RK4; không chứng minh PDE, QFI/SLD/QCRB, geodesic integration, natural gradient |
| `ads-cft-neuralese` | `AdSCFT.lean` | 9 | Boost Lorentz hữu tỉ bảo toàn Q/Minkowski; Givens 2×2 trực giao/tái tạo; `64/4=16` | Không chứng minh entropy log Ryu–Takayanagi, strong subadditivity, mạng MERA 64→4 bốn tầng |
| `koopman-neuralese` | `KoopmanMFG.lean` | 11 | Pullback tuyến tính, EDMD conditional exact linearization, policy chuẩn hóa, mass 2-cell | `T(Ψx)=Ψ(Fx)` là giả thiết; không chứng minh fit EDMD/ridge/hồi quy hay Nash exploitability |
| `jko-neuralese` | `JKO.lean` | 6 | Thế bậc hai `kx²/2`: proximal step, tiêu tán năng lượng mọi bước; mass 2-cell; Gibbs 2-outcome | Không có log entropy/Helmholtz thực, double-well Kramers, PDE 1D/2D, Schrödinger bridge/Sinkhorn, W2 |
| `jepa-neuralese` (satellite) | `JEPA.lean` | 5 | Cauchy–Schwarz 2-sample, canonical corr `≤1`, collapse 0, residual variance `≥0` | Không chứng minh Rust f32 Jacobi/whitening/CCA đa chiều, transfer tasks hay benchmark 20-seed; working tree có sửa đổi sẵn |
| `neuralese-sdk` | `NeuraleseSDK.lean` | 12 | Layout 52/76B, header `SPEC_V01`, port `keyed_mac64` khớp tag + tamper | Chỉ v0.1; chưa port HMAC-SHA256 v0.2, HKDF/ChaCha20-Poly1305 v0.3, X25519/epoch v0.4, proxy/safetensors/MCP |
| `neuralese-pocket-lab` | `PocketLab.lean` | 8 | X25519 vector RFC 7748 §5.2, DH §6.1, public keys, low-order zero; header `VEC_V02/03/04` | Repo tuyên bố 15/15 self-test; mới 4 nhóm crypto/header; thiếu HMAC/HKDF/ChaCha20/Poly1305/AEAD/decrypt/reflection + app Android |
| `universal-cognitive-bus` | `UniversalCognitiveBus.lean` | 5 | `¬¬` sheafify idempotent 32 mask + top; xy-rotation bảo toàn norm 3-vector; inner-product 2-D; ratio 16 | Không gồm MERA 64-D, full SO(3) Casimir, checkpoint `K=3`, C15 erasure, NeuraleseBench-v2 |
| (nền tảng) | `Basic.lean` | 10 | Lemma hữu tỉ dùng chung | không phải định lý của repo |

Tổng: **144** khai báo (Basic 10 + 134 định lý repo/model); `neuralese-remediation`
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
