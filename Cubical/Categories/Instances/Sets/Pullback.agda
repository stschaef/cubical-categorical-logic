module Cubical.Categories.Instances.Sets.Pullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma

open import Cubical.Categories.Instances.Sets
open import Cubical.Categories.Limits.Pullback using (isPullback ; cospan)

private
  variable ℓ : Level

module _ {L M R P : hSet ℓ} {s₁ : ⟨ L ⟩ → ⟨ M ⟩} {s₂ : ⟨ R ⟩ → ⟨ M ⟩}
  {p₁ : ⟨ P ⟩ → ⟨ L ⟩} {p₂ : ⟨ P ⟩ → ⟨ R ⟩}
  {H : (λ x → s₁ (p₁ x)) ≡ (λ x → s₂ (p₂ x))} where

  isPullbackSETPointwise :
    (∀ a b → s₁ a ≡ s₂ b → ∃![ x ∈ ⟨ P ⟩ ] (a ≡ p₁ x) × (b ≡ p₂ x))
    → isPullback (SET ℓ) (cospan L M R s₁ s₂) {P} p₁ p₂ H
  isPullbackSETPointwise pt h k H' =
    ( (λ z → gap z .fst .fst)
    , funExt (λ z → gap z .fst .snd .fst)
    , funExt (λ z → gap z .fst .snd .snd))
    , λ (hk , e₁ , e₂) → Σ≡Prop
      (λ _ → isProp× (isSetΠ (λ _ → L .snd) _ _) (isSetΠ (λ _ → R .snd) _ _))
      (funExt λ z → cong fst
        (gap z .snd (hk z , funExt⁻ e₁ z , funExt⁻ e₂ z)))
    where
    gap : ∀ z → ∃![ x ∈ ⟨ P ⟩ ] (h z ≡ p₁ x) × (k z ≡ p₂ x)
    gap z = pt (h z) (k z) (funExt⁻ H' z)
