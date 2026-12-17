{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Instances.Sets.SumOfHoms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.NaturalTransformation.Cartesian
open import Cubical.Categories.Instances.Sets
open import Cubical.Foundations.Structure
open import Cubical.Categories.Limits.Pullback using (isPullback ; cospan)

private
  variable
    ℓB ℓB' ℓC ℓC' ℓW ℓ : Level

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

open Functor
open NatTrans

module _ {C : Category ℓC ℓC'} {W : Type ℓW} (isSetW : isSet W)
  (c : W → C .Category.ob) where
  private
    module C = Category C

  ΣHom : Functor C (SET (ℓ-max ℓW ℓC'))
  ΣHom .F-ob x = (Σ[ w ∈ W ] C [ c w , x ]) , isSetΣ isSetW λ _ → C.isSetHom
  ΣHom .F-hom f (w , g) = w , g C.⋆ f
  ΣHom .F-id = funExt λ (w , g) → cong (w ,_) (C.⋆IdR g)
  ΣHom .F-seq f f' = funExt λ (w , g) → cong (w ,_) (sym (C.⋆Assoc g f f'))

  private
    sndPath : ∀ {w z} {a b : C [ c w , z ]}
      → Path (Σ[ w ∈ W ] C [ c w , z ]) (w , a) (w , b) → a ≡ b
    sndPath {z = z} {a} {b} e =
      subst (λ q → PathP (λ i → C [ c (q i) , z ]) a b)
        (isSetW _ _ (cong fst e) refl) (cong snd e)

  module _ {B : Category ℓB ℓB'} {F G : Functor B C} (α : NatTrans F G)
    (α-cart : isCartesian α) where

    ΣHom-cart : isCartesian (ΣHom ∘ʳ α)
    ΣHom-cart {x} {y} f =
      isPullbackSETPointwise {H = (ΣHom ∘ʳ α) .N-hom f} λ (w , u) (v , t) e →
      J (λ v q → ∀ t → PathP (λ i → C [ c (q i) , G ⟅ y ⟆ ]) (u C.⋆ α ⟦ y ⟧)
          (t C.⋆ G ⟪ f ⟫)
        → ∃![ x' ∈ Σ[ w ∈ W ] C [ c w , F ⟅ x ⟆ ] ]
          (Path (Σ[ w ∈ W ] C [ c w , F ⟅ y ⟆ ]) (w , u)
            (x' .fst , x' .snd C.⋆ F ⟪ f ⟫))
          × (Path (Σ[ w ∈ W ] C [ c w , G ⟅ x ⟆ ]) (v , t)
            (x' .fst , x' .snd C.⋆ α ⟦ x ⟧)))
        (base w u) (cong fst e) t (cong snd e)
      where
      base : ∀ w u t → u C.⋆ α ⟦ y ⟧ ≡ t C.⋆ G ⟪ f ⟫ → _
      base w u t r =
        ((w , pb .fst .fst) , cong (w ,_) (pb .fst .snd .fst)
          , cong (w ,_) (pb .fst .snd .snd))
        , λ ((w' , g') , e₁ , e₂) → Σ≡Prop
          (λ _ → isProp× (ΣHom .F-ob _ .snd _ _) (ΣHom .F-ob _ .snd _ _))
          (J (λ w' q → ∀ g'
              → PathP (λ i → C [ c (q i) , F ⟅ y ⟆ ]) u (g' C.⋆ F ⟪ f ⟫)
              → Path (Σ[ w ∈ W ] C [ c w , G ⟅ x ⟆ ]) (w , t)
                  (w' , g' C.⋆ α ⟦ x ⟧)
              → Path (Σ[ w ∈ W ] C [ c w , F ⟅ x ⟆ ]) (w , pb .fst .fst)
                  (w' , g'))
            (λ g' r₁ e₂' → cong (w ,_)
              (cong fst (pb .snd (g' , r₁ , sndPath e₂'))))
            (cong fst e₁) g' (cong snd e₁) e₂)
        where
        pb = α-cart f u t r
