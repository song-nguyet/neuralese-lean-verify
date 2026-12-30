# Neuralese Lean 4 Verification Suite

Bộ kiểm chứng hình thức bằng **Lean 4** cho lõi toán học của **13 repository**
trong hệ sinh thái Neuralese `@song-nguyet` (chạy native trên Android ARM64,
Lean v4.37.1, không cần Mathlib).

- Tổng cộng: **139 định lý** trong 14 module (chưa kể 10 lemma phụ trợ trong `Basic.lean`),
  **0 `sorry`**, **0 axiom tự thêm**.
- Mọi định lý được kernel Lean kiểm tra khi chạy `lake build`.
- Các phép kiểm tra số học cụ thể (ma trận hữu tỉ, vector test vector, X25519,
  bộ lọc hữu hạn 5 thế giới, keyed MAC) dùng `decide +native` (native evaluator
  của Lean); các định lý cấu trúc dùng chứng minh thuần (`grind`, quy nạp, `simp`).

## Chạy kiểm chứng

```sh
cd ~/projects/neuralese-lean-verify
./verify.sh
```

`verify.sh` thực hiện:
1. `lake build` — biên dịch toàn bộ module và kiểm tra kernel.
2. Chạy executable `neuralese-verify` in bảng tổng hợp 13 repo.
3. Kiểm tra không có `axiom`/`sorry` trong `NeuraleseVerify/`.
4. `lake env lean AxiomAudit.lean` — in axiom của 32 định lý tiêu biểu
   (xác nhận không có `sorryAx`; chỉ có axiom chuẩn của Lean và axiom
   `decide +native` cho kiểm tra hữu hạn).

## Độ bao phủ theo repository

| Repository | Module Lean | Số định lý | Nội dung được kiểm chứng |
|---|---|---:|---|
| `neuralese-stego-sspj` | `SSPJ.lean` | 20 | Projector trực giao `P/Q`: idempotent, `P⊥Q`, Pythagoras `‖h‖²=‖Ph‖²+‖Qh‖²`, co rút `‖Ph‖²≤‖h‖²`; SSPJ `D_{γ,σ}` giữ nguyên thành phần chính `P(Dh)=Ph`; bất biến qua mọi số hop `P(Dⁿh)=Ph`; triệt tiêu tail khi `γ=σ=0`; phân rã affine của tail. |
| `axiom-latentshark` | `AxiomShark.lean` | 7 | Chứng thư ProofForge: `eq_sym`, `eq_trans`, `congr_arg`, `sspj_principal_zero_distortion`, `sspj_double_cascade_invariance`, `sspj_all_n_hops_invariance` theo quy nạp trên `Nat`. |
| `holoneuralese` | `HoloNeuralese.lean` | 14 | Đại số tích chập vòng `C₄`: phần tử delta, nghịch đảo shift, `unbind` chính xác không self-noise, isometry `‖u*x‖=‖x‖`, tính nội xạ của bind; định lý trừu tượng `unbind_exact` cho mọi chiều; nhóm quay hữu tỉ `[[c,-s],[s,c]]` bảo toàn norm, hợp thành và nghịch đảo. |
| `category-topos-neuralese` | `CategoryTopos.lean` | 10 | Mô hình 5 thế giới: đúng **9** sieve trong `Ω`; **729/729** triple thỏa Heyting exponential adjunction; đúng **7** witness phá loại trừ trung `EM`; Glivenko `¬¬(S∪¬S)=⊤`; axiom Lawvere–Tierney; chứng minh tổng quát cho poset bất kỳ (adjunction + Glivenko). |
| `sheaf-neuralese` | `SheafCohomology.lean` | 7 | Phức đối dây chuyền `δ₁∘δ₀=0`; `H⁰=ker δ₀` đúng bằng các 0-cochain hằng; trực giao exact/coexact `⟨δ₀x, δ₁ᵀφ⟩=φ·δ₁δ₀x=0`; Hodge năng lượng Pythagoras; holonomy quay 90° không có section toàn cục khác 0. |
| `yang-mills-rg-neuralese` | `YangMillsRG.lean` | 13 | Ma trận 3×3 hữu tỉ: `mul_assoc`, `trace_mul_comm`, cyclic trace; `SO(2)⊂SO(3)` trực giao và hợp thành; **bất biến gauge của vết Wilson plaquette** dưới `G_i` khả nghịch tùy ý; decimation Kadanoff–Wilson bảo toàn tổng điện tích. |
| `quantum-fisher-neuralese` | `QuantumFisher.lean` | 17 | Trạng thái Bell `|Φ⁺⟩`: `Tr=1`, `<Z⊗Z>=1`, CHSH hữu tỉ góc `(3/5,4/5)` = **14/5 > 2**; kênh dephasing `Z` cục bộ (jump `Z_A, Z_B` giao hoán với `Z⊗Z`) → trạng thái chéo, CHSH = **6/5 ≤ 2**, coherence `ρ₀₃=0`, giữ `Tr=1`, `<Z⊗Z>=1`, idempotent; witness Hellinger hữu tỉ `a·b=8/9` ⇒ `d_H²=2/9`. |
| `ads-cft-neuralese` | `AdSCFT.lean` | 9 | Boost Lorentz hữu tỉ bảo toàn dạng hyperboloid `Q=t²−x²−y²` và dạng song tuyến Minkowski (bất biến khoảng cách hyperbolic); Givens `[[c,-s],[s,c]]` trực giao, bảo toàn norm, nghịch đảo tái tạo chính xác biên (MERA holographic reconstruction); tỉ lệ nén MERA `64/4=16`. |
| `koopman-neuralese` | `KoopmanMFG.lean` | 11 | Toán tử Koopman `K_F g = g∘F` tuyến tính; `K_Fⁿ g = g∘Fⁿ`; **EDMD exact linearization**: nếu `T(Ψ(x))=Ψ(F(x))` thì `Tⁿ(Ψ(x))=Ψ(Fⁿ(x))` cho mọi `n`; Boltzmann policy chuẩn hóa tổng 1; bảo toàn khối lượng Fokker–Planck; lift 9 chiều có độ dài 9. |
| `jko-neuralese` | `JKO.lean` | 6 | Bước proximal JKO cho thế bậc hai `V=kx²/2`: `x⁺=x/(1+τk)`; đẳng thức tiêu tán `V(x)−V(x⁺)−(x⁺−x)²/(2τ)=τk²(x⁺)²(1+τk)/2 ≥ 0`; năng lượng không tăng dọc mọi quỹ đạo hữu hạn; bảo toàn khối lượng; Gibbs 2 trạng thái chuẩn hóa. |
| `jepa-neuralese` | `JEPA.lean` | 5 | Cauchy–Schwarz hữu tỉ 2 chiều; hệ quả tương quan chuẩn hóa sau whitening `ρ² ≤ 1`; chế độ collapse: cross-covariance bằng 0 ⇒ phổ chuẩn hóa bằng 0; phương sai dư của predictor tuyến tính tối ưu `≥ 0`. |
| `neuralese-sdk` | `NeuraleseSDK.lean` | 12 | Độ dài khung 52B (v0.1) và 76B (v0.2–v0.4) từ phân rã trường; phiên bản dây `0x02..0x05`; giải mã header `SPEC_V01_HEX` (magic `NTP2`, version `0x02`, flags `0x1f`, dims `(64,4,4)`, witness mask `0x3ff`, CHSH×10⁴ `14142`, Heyting `729`); cảng Lean của `keyed_mac64` khớp tag `0x22f6b2d92560dc5e` và **từ chối frame đã lật 1 bit payload**. |
| `neuralese-pocket-lab` | `PocketLab.lean` | 8 | Cảng Lean RFC 7748 X25519: vector #1 (RFC 7748 §5.2), bí mật chung Alice/Bob (§6.1), public key Alice/Bob, khóa công khai low-order toàn 0 → bí mật toàn 0 (guard từ chối); header 3 vector nhúng `VEC_V02/03/04`: đủ 76B, magic `NTP2`, version `0x03/0x04/0x05`, flags `0x1f`, bit MERA bật, dims 64/4. |
| (nền tảng) | `Basic.lean` | 10 | Lemma hữu tỉ dùng chung: bình phương không âm, thương không âm/dương, thứ tự hiệu. |

`neuralese-remediation` là bản snapshot sao chép của 13 repo trên (không có mã
riêng), nên được kiểm chứng bởi chính 13 module này. `holoneuralese-science`
(remote mới, chỉ chứa script thực nghiệm benchmark) không nằm trong 13 repo lõi
và không được mô hình hóa ở đây.

## Kết quả kiểm chứng

```
lake build → Build completed successfully (52 jobs)     (~15 s, 7 nhân ARM64)
./.lake/build/bin/neuralese-verify → Repositories covered: 13
AxiomAudit.lean → 32 định lý tiêu biểu, không có sorryAx
```

## Giới hạn (trung thực)

- Đây là **mô hình hóa lõi toán học** trên `Rat`/mô hình hữu hạn chính xác,
  không phải chứng minh toàn bộ mã nguồn Rust/Python/WASM/Android của từng repo.
- Các tuyên bố thực nghiệm (RMSE, phần trăm, thời gian, benchmark trên LLM thật,
  kết quả huấn luyện, đo TPR/FPR...) **không** được Lean xác nhận; chúng phụ
  thuộc dữ liệu/trọng số và tái lập thực nghiệm.
- Một số định lý số học cụ thể dùng `decide +native`; axiom native tương ứng
  được liệt kê tường minh trong `AxiomAudit.lean`.
- `neuralese-pocket-lab`: 4/15 mục crypto self-test được cảng sang Lean (X25519
  RFC vectors + 3 vector khung NTP); 11 mục còn lại (HMAC/HKDF/ChaCha20/
  Poly1305/AEAD/decrypt vectors) vẫn do bộ test JS gốc kiểm tra, chưa cảng đủ
  sang Lean.
