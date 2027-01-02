import NeuraleseVerify.JEPA

open Neuralese.JEPA

private def predictor : Fin 2 → Rat := fun i => if i.val = 0 then 1 else 2
private def target : Fin 2 → Rat := fun i => if i.val = 0 then 2 else 1
private def zeroPredictor : Fin 2 → Rat := fun _ => 0

example : linearPredictorRidgeSlope predictor target 1 = 2 / 3 := by decide +kernel
example : linearPredictorRidgeLoss predictor target 1 (2 / 3) = 7 / 3 := by decide +kernel
example : linearPredictorRidgeLoss predictor target 1 (-1) = 19 := by decide +kernel
example : linearPredictorRidgeSlope predictor (fun i => -target i) (1 / 2) = -8 / 11 := by
  decide +kernel

example : linearPredictorRidgeSlope zeroPredictor target 1 = 0 := by decide +kernel
example : linearPredictorRidgeLoss zeroPredictor target 1 7 = 54 := by decide +kernel
example : linearPredictorRidgeSlope (n := 0) (fun _ => 1) (fun _ => 2) 2 = 0 := by
  decide +kernel
example : linearPredictorRidgeLoss (n := 0) (fun _ => 1) (fun _ => 2) 2 (-3) = 18 := by
  decide +kernel

example {n : Nat} (u v : Fin n → Rat) (lambda slope : Rat) (h : 0 < lambda) :
    linearPredictorRidgeLoss u v lambda slope =
      dotFin v v - (dotFin u v)^2 / (dotFin u u + lambda) +
        (dotFin u u + lambda) * (slope - linearPredictorRidgeSlope u v lambda)^2 :=
  linear_predictor_ridge_loss_decomposition_fin u v lambda slope h

example {n : Nat} (u v : Fin n → Rat) (lambda slope : Rat) (h : 0 < lambda) :
    linearPredictorRidgeLoss u v lambda (linearPredictorRidgeSlope u v lambda) ≤
      linearPredictorRidgeLoss u v lambda slope :=
  linear_predictor_ridge_minimizes_fin u v lambda slope h

example {n : Nat} (u v : Fin n → Rat) (lambda slope : Rat) (h : 0 < lambda) :
    linearPredictorRidgeLoss u v lambda slope =
      linearPredictorRidgeLoss u v lambda (linearPredictorRidgeSlope u v lambda) ↔
      slope = linearPredictorRidgeSlope u v lambda :=
  linear_predictor_ridge_loss_eq_min_iff_fin u v lambda slope h


private def ridgeTarget : Fin 2 → Rat := fun i => if i.val = 0 then 2 else 1
example : ridgeCorrSq predictor ridgeTarget 1 = 4 / 9 := by decide +kernel
example : ridgeCorrSq zeroPredictor ridgeTarget 1 = 0 := by decide +kernel
example : ridgeCorrSq (n := 0) (fun _ => 1) (fun _ => 2) 2 = 0 := by decide +kernel
example : ridgeCorrSq predictor (fun i => -ridgeTarget i) (1 / 2) = 64 / 121 := by decide +kernel
example : ridgeCorrSq predictor ridgeTarget 0 = 16 / 25 := by decide +kernel
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) (h : 0 ≤ lambda) :
    ridgeCorrSq u v lambda ≤ 1 := ridge_corr_sq_le_one_fin u v lambda h
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) (h : 0 < lambda) :
    0 ≤ ridgeCorrSq u v lambda := ridge_corr_sq_nonneg_fin u v lambda h
example {n : Nat} (u v : Fin n → Rat) :
    ridgeCorrSq u v 0 = corrSq (dotFin u v) (dotFin u u) (dotFin v v) :=
  ridge_corr_sq_zero_ridge u v
example : ridgeCorrSq predictor ridgeTarget 1 < 1 := by decide +kernel
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) (h : 0 < lambda) :
    ridgeCorrSq u v lambda < 1 := ridge_corr_sq_lt_one_fin u v lambda h
example {n : Nat} (u v : Fin n → Rat) : dotFin u v = dotFin v u := dotFin_comm u v
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) :
    ridgeCorrSq u v lambda = ridgeCorrSq v u lambda := ridge_corr_sq_comm u v lambda
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) (h : 0 < lambda) :
    ridgeCorrSq u v lambda = 0 ↔ dotFin u v = 0 := ridge_corr_sq_eq_zero_iff u v lambda h
example : dotFin zeroPredictor ridgeTarget = 0 := by decide +kernel
example {n : Nat} (u w v : Fin n → Rat) :
    dotFin (fun i => u i + w i) v = dotFin u v + dotFin w v := dotFin_add_left u w v
example {n : Nat} (c : Rat) (u v : Fin n → Rat) :
    dotFin (fun i => c * u i) v = c * dotFin u v := dotFin_smul_left c u v
example {n : Nat} (c : Rat) (u v : Fin n → Rat) :
    dotFin u (fun i => c * v i) = c * dotFin u v := dotFin_smul_right c u v
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) :
    ridgeCorrSq (fun i => -u i) v lambda = ridgeCorrSq u v lambda :=
  ridge_corr_sq_neg_left u v lambda
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) :
    ridgeCorrSq u (fun i => -v i) lambda = ridgeCorrSq u v lambda :=
  ridge_corr_sq_neg_right u v lambda
example : ridgeCorrSq (fun i => -predictor i) ridgeTarget 1 = 4 / 9 := by decide +kernel
example : ridgeCorrSq predictor (fun i => -ridgeTarget i) 1 = 4 / 9 := by decide +kernel
example : ridgeCorrSq predictor ridgeTarget 2 ≤ ridgeCorrSq predictor ridgeTarget 1 := by decide +kernel
example {n : Nat} (u v : Fin n → Rat) {lambda1 lambda2 : Rat}
    (h1 : 0 < lambda1) (h12 : lambda1 ≤ lambda2) :
    ridgeCorrSq u v lambda2 ≤ ridgeCorrSq u v lambda1 :=
  ridge_corr_sq_antitone_fin u v h1 h12
example : ridgeCorrSq predictor ridgeTarget 1 ≤
    corrSq (dotFin predictor ridgeTarget) (dotFin predictor predictor)
      (dotFin ridgeTarget ridgeTarget) := by decide +kernel
example {n : Nat} (u v : Fin n → Rat) {lambda : Rat} (h : 0 ≤ lambda) :
    ridgeCorrSq u v lambda ≤ corrSq (dotFin u v) (dotFin u u) (dotFin v v) :=
  ridge_corr_sq_le_corr_sq_fin u v h
example {n : Nat} (v : Fin n → Rat) : dotFin (fun _ => 0) v = 0 := dotFin_zero_left v
example {n : Nat} (u : Fin n → Rat) : dotFin u (fun _ => 0) = 0 := dotFin_zero_right u
example {n : Nat} (u v : Fin n → Rat) (lambda : Rat) :
    ridgeCorrSq (fun i => -u i) (fun i => -v i) lambda = ridgeCorrSq u v lambda :=
  ridge_corr_sq_neg_both u v lambda
