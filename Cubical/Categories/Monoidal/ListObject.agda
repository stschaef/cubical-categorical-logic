{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Monoidal.ListObject where


open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Monoidal.Base
open import Cubical.Categories.Monoidal.Properties
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Instances.StructureOver
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Presheaf.Representable

private
  variable
    ℓC ℓC' : Level

module _ (M : MonoidalCategory ℓC ℓC') {ℓX} {X : Type ℓX}
  (A : X → MonoidalCategory.ob M) where
  private
    module M = MonoidalCategory M

  ListAlgStructure : StructureOver M.C (ℓ-max ℓC' ℓX) (ℓ-max ℓC' ℓX)
  ListAlgStructure .StructureOver.ob[_] B =
    M.C [ M.unit , B ] × (∀ x → M.C [ A x M.⊗ B , B ])
  ListAlgStructure .StructureOver.Hom[_][_,_] f (n , c) (n' , c') =
    (n M.⋆ f ≡ n') × (∀ x → c x M.⋆ f ≡ (M.id M.⊗ₕ f) M.⋆ c' x)
  ListAlgStructure .StructureOver.idᴰ {p = n , c} =
    M.⋆IdR n
    , λ x → M.⋆IdR (c x)
      ∙ sym (cong (λ k → k M.⋆ c x) (M.─⊗─ .Functor.F-id) ∙ M.⋆IdL (c x))
  ListAlgStructure .StructureOver._⋆ᴰ_ {f = f} {g} {n , c} {n' , c'} {n'' , c''}
    (pn , pc) (qn , qc) =
    sym (M.⋆Assoc n f g) ∙ cong (λ k → k M.⋆ g) pn ∙ qn
    , λ x → sym (M.⋆Assoc (c x) f g)
      ∙ cong (λ k → k M.⋆ g) (pc x)
      ∙ M.⋆Assoc (M.id M.⊗ₕ f) (c' x) g
      ∙ cong (λ k → (M.id M.⊗ₕ f) M.⋆ k) (qc x)
      ∙ sym (M.⋆Assoc (M.id M.⊗ₕ f) (M.id M.⊗ₕ g) (c'' x))
      ∙ cong (λ k → k M.⋆ c'' x) (sym (id⊗-seq M f g))
  ListAlgStructure .StructureOver.isPropHomᴰ =
    isProp× (M.isSetHom _ _) (isPropΠ λ _ → M.isSetHom _ _)

  LISTALGᴰ : Categoryᴰ M.C (ℓ-max ℓC' ℓX) (ℓ-max ℓC' ℓX)
  LISTALGᴰ = StructureOver→Catᴰ ListAlgStructure

  LISTALG : Category _ _
  LISTALG = ∫C LISTALGᴰ

  ListAlgebra : Type _
  ListAlgebra = LISTALG .Category.ob

  ListObject : Type _
  ListObject = Initial' LISTALG

  mkListObject : (L : M.ob) (nil : M.C [ M.unit , L ])
    (cons : ∀ x → M.C [ A x M.⊗ L , L ])
    (fold : ∀ {B} → M.C [ M.unit , B ] → (∀ x → M.C [ A x M.⊗ B , B ])
      → M.C [ L , B ])
    (fold-nil : ∀ {B} (n : M.C [ M.unit , B ]) (c : ∀ x → M.C [ A x M.⊗ B , B ])
      → nil M.⋆ fold n c ≡ n)
    (fold-cons : ∀ {B} (n : M.C [ M.unit , B ])
      (c : ∀ x → M.C [ A x M.⊗ B , B ])
      → ∀ x → cons x M.⋆ fold n c ≡ (M.id M.⊗ₕ fold n c) M.⋆ c x)
    (fold-η : ∀ {B} (n : M.C [ M.unit , B ]) (c : ∀ x → M.C [ A x M.⊗ B , B ])
      (h : M.C [ L , B ])
      → nil M.⋆ h ≡ n → (∀ x → cons x M.⋆ h ≡ (M.id M.⊗ₕ h) M.⋆ c x)
      → h ≡ fold n c)
    → ListObject
  mkListObject L nil cons fold fold-nil fold-cons fold-η
    .UniversalElement.vertex = L , nil , cons
  mkListObject L nil cons fold fold-nil fold-cons fold-η
    .UniversalElement.element = tt
  mkListObject L nil cons fold fold-nil fold-cons fold-η
    .UniversalElement.universal (B , n , c) =
    isoToIsEquiv (iso (λ _ → tt)
      (λ _ → fold n c , fold-nil n c , fold-cons n c) (λ _ → refl)
      λ (h , hn , hc) → sym
        (Σ≡Prop (λ _ → StructureOver.isPropHomᴰ ListAlgStructure)
          (fold-η n c h hn hc)))

module ListObjectNotation {M : MonoidalCategory ℓC ℓC'} {ℓX} {X : Type ℓX}
  {A : X → MonoidalCategory.ob M} (lo : ListObject M A) where
  private
    module M = MonoidalCategory M
    module lo = InitialNotation lo

    foldHom : ∀ (B : ListAlgebra M A) → LISTALG M A [ lo.𝟘 , B ]
    foldHom B = lo.absurd

  L : M.ob
  L = lo.𝟘 .fst

  nil : M.C [ M.unit , L ]
  nil = lo.𝟘 .snd .fst

  cons : ∀ x → M.C [ A x M.⊗ L , L ]
  cons = lo.𝟘 .snd .snd

  fold : ∀ {B} → M.C [ M.unit , B ] → (∀ x → M.C [ A x M.⊗ B , B ])
    → M.C [ L , B ]
  fold n c = foldHom (_ , n , c) .fst

  fold-nil : ∀ {B} (n : M.C [ M.unit , B ]) (c : ∀ x → M.C [ A x M.⊗ B , B ])
    → nil M.⋆ fold n c ≡ n
  fold-nil n c = foldHom (_ , n , c) .snd .fst

  fold-cons : ∀ {B} (n : M.C [ M.unit , B ]) (c : ∀ x → M.C [ A x M.⊗ B , B ])
    → ∀ x → cons x M.⋆ fold n c ≡ (M.id M.⊗ₕ fold n c) M.⋆ c x
  fold-cons n c = foldHom (_ , n , c) .snd .snd

  fold-η : ∀ {B} (n : M.C [ M.unit , B ]) (c : ∀ x → M.C [ A x M.⊗ B , B ])
    (h : M.C [ L , B ])
    → nil M.⋆ h ≡ n → (∀ x → cons x M.⋆ h ≡ (M.id M.⊗ₕ h) M.⋆ c x)
    → h ≡ fold n c
  fold-η n c h hn hc = cong fst
    (lo.𝟘extensionality {f = h , hn , hc} {g = foldHom (_ , n , c)})
