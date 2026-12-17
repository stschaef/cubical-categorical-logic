{-# OPTIONS --lossy-unification #-}
module
  Cubical.Categories.Displayed.Instances.Codomain.Along.Sets.Exponential
  where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Equiv.Dependent
open import Cubical.Functions.FunExtEquiv using (funExtDep)

open import Cubical.Data.Sigma
open import Cubical.Data.Unit

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.NaturalTransformation
open import Cubical.Categories.NaturalTransformation.Cartesian
open import Cubical.Categories.Instances.Sets hiding (PullbacksSET)
open import Cubical.Categories.Instances.Sets.Properties
  using (PullbacksSET ; BinProductsSET)
open import Cubical.Categories.Limits.BinProduct.More
open import Cubical.Categories.Exponentials.Small
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Representable.More
open import Cubical.Categories.Presheaf.Morphism.Alt
  using (PshIso→Isos ; PshHom)
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Representable
open import
  Cubical.Categories.Displayed.Presheaf.Uncurried.Constructions.ExponentialD
open import Cubical.Categories.Displayed.Instances.Codomain.Along.Base
open import Cubical.Categories.Displayed.Instances.Codomain.Along.BinProduct
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
  using (BinProductsᴰ)

private
  variable
    ℓM ℓM' ℓ : Level

open Functor
open isIsoOver

module _ {M : Category ℓM ℓM'} (W : Functor M (SET ℓ))
  (bp : BinProducts M) (exps : AllExponentiable M bp)
  (π₁-cart : ∀ A → isCartesian
    (W ∘ʳ BinProductsWithNotation.π₁Nat (λ c → bp (c , A)))) where
  open CodomainAlongNotation W
  private
    module M = Category M

    W[_] : ∀ {x y} → M [ x , y ] → ⟨ W ⟅ x ⟆ ⟩ → ⟨ W ⟅ y ⟆ ⟩
    W[ g ] = W ⟪ g ⟫

    bpᴰ : BinProductsᴰ Cᴰ bp
    bpᴰ = BinProductsᴰCodomain W PullbacksSET BinProductsSET bp

  module _ {A B : M.ob} (Aᴰ : Cᴰ.ob[ A ]) (Bᴰ : Cᴰ.ob[ B ]) where
    private
      module ⇒ = ExponentialNotation (λ c → bp (c , A)) (exps A B)
      module AB = BinProductNotation (bp (⇒.vert , A))
      module -×A = BinProductsWithNotation (λ c → bp (c , A))

      T U : Type ℓ
      T = ⟨ W ⟅ ⇒.vert ⟆ ⟩
      U = ⟨ W ⟅ AB.vert ⟆ ⟩

      H : T → Type ℓ
      H t = ∀ (u : U) (a : ⟨ Aᴰ .fst ⟩)
        → (W[ AB.π₁ ] u , W[ AB.π₂ ] u) ≡ (t , Aᴰ .snd a)
        → fiber (Bᴰ .snd) (W[ ⇒.app ] u)

      isSetFiber : ∀ u → isSet (fiber (Bᴰ .snd) (W[ ⇒.app ] u))
      isSetFiber u = isSetΣ (Bᴰ .fst .snd)
        (λ _ → isProp→isSet ((W ⟅ B ⟆) .snd _ _))

      Z : hSet ℓ
      Z = Σ T H , isSetΣ ((W ⟅ ⇒.vert ⟆) .snd)
        (λ _ → isSetΠ3 λ u _ _ → isSetFiber u)

      isPropDom : ∀ u a t
        → isProp ((W[ AB.π₁ ] u , W[ AB.π₂ ] u) ≡ (t , Aᴰ .snd a))
      isPropDom u a t =
        isSet× ((W ⟅ ⇒.vert ⟆) .snd) ((W ⟅ A ⟆) .snd) _ _

      Z≡ : {z z' : ⟨ Z ⟩} (p : z .fst ≡ z' .fst)
        → (∀ u a e e' → z .snd u a e .fst ≡ z' .snd u a e' .fst)
        → z ≡ z'
      Z≡ {z} {z'} p q = ΣPathP (p , λ i u a →
        funExtDep {A = λ i → (W[ AB.π₁ ] u , W[ AB.π₂ ] u) ≡ (p i , Aᴰ .snd a)}
          {B = λ _ _ → fiber (Bᴰ .snd) (W[ ⇒.app ] u)}
          {f = z .snd u a} {g = z' .snd u a}
          (λ {e₀} {e₁} _ →
            Σ≡Prop (λ b → (W ⟅ B ⟆) .snd (Bᴰ .snd b) (W[ ⇒.app ] u))
              (q u a e₀ e₁)) i)

      H-cong : (z : ⟨ Z ⟩) {u u' : U} (a : ⟨ Aᴰ .fst ⟩) (p : u ≡ u')
        (e : _) (e' : _)
        → z .snd u a e .fst ≡ z .snd u' a e' .fst
      H-cong z a p e e' i =
        z .snd (p i) a
          (isProp→PathP (λ i → isPropDom (p i) a (z .fst)) e e' i) .fst

      vert : Cᴰ.ob[ ⇒.vert ]
      vert = Z , fst

      app : Cᴰ [ ⇒.app ][ bpᴰ vert Aᴰ .fst , Bᴰ ]
      app .fst ((u , (z , a)) , e) = z .snd u a e .fst
      app .snd = funExt λ ((u , (z , a)) , e) → z .snd u a e .snd

      module _ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {f : M [ -×A._×a Γ , B ]}
        (fᴰ : Cᴰ [ f ][ bpᴰ Γᴰ Aᴰ .fst , Bᴰ ]) where
        module ΓA = BinProductNotation (bp (Γ , A))

        module _ (u : U) (γ : ⟨ Γᴰ .fst ⟩) (a : ⟨ Aᴰ .fst ⟩)
          (e : (W[ AB.π₁ ] u , W[ AB.π₂ ] u)
            ≡ (W[ ⇒.lda f ] (Γᴰ .snd γ) , Aᴰ .snd a)) where
          private
            sq = π₁-cart A (⇒.lda f) {d = Unit* , isSetUnit*}
              (λ _ → u) (λ _ → Γᴰ .snd γ) (funExt λ _ → cong fst e)

          gap : ⟨ W ⟅ ΓA.vert ⟆ ⟩
          gap = sq .fst .fst tt*

          gapβ₁ : W[ -×A.×aF ⟪ ⇒.lda f ⟫ ] gap ≡ u
          gapβ₁ = sym (funExt⁻ (sq .fst .snd .fst) tt*)

          gapβ₂ : W[ ΓA.π₁ ] gap ≡ Γᴰ .snd γ
          gapβ₂ = sym (funExt⁻ (sq .fst .snd .snd) tt*)

          gapπ₂ : W[ ΓA.π₂ ] gap ≡ Aᴰ .snd a
          gapπ₂ = cong (λ g → W[ g ] gap) (sym AB.×β₂)
            ∙ funExt⁻ (W .F-seq _ _) gap
            ∙ cong W[ AB.π₂ ] gapβ₁
            ∙ cong snd e

          gapApp : W[ f ] gap ≡ W[ ⇒.app ] u
          gapApp = cong (λ g → W[ g ] gap) (sym ⇒.⇒ue.β)
            ∙ funExt⁻ (W .F-seq _ _) gap
            ∙ cong W[ ⇒.app ] gapβ₁

          gap-unique : (v : ⟨ W ⟅ ΓA.vert ⟆ ⟩)
            → W[ -×A.×aF ⟪ ⇒.lda f ⟫ ] v ≡ u → W[ ΓA.π₁ ] v ≡ Γᴰ .snd γ
            → gap ≡ v
          gap-unique v p q = cong (λ c → c .fst tt*)
            (sq .snd ((λ _ → v) , funExt (λ _ → sym p) , funExt (λ _ → sym q)))

          point : ⟨ bpᴰ Γᴰ Aᴰ .fst .fst ⟩
          point = (gap , (γ , a)) , ΣPathP (gapβ₂ , gapπ₂)

          out : fiber (Bᴰ .snd) (W[ ⇒.app ] u)
          out = fᴰ .fst point , funExt⁻ (fᴰ .snd) point ∙ gapApp

          point-unique : (v : ⟨ W ⟅ ΓA.vert ⟆ ⟩)
            → W[ -×A.×aF ⟪ ⇒.lda f ⟫ ] v ≡ u
            → (e' : (W[ ΓA.π₁ ] v , W[ ΓA.π₂ ] v) ≡ (Γᴰ .snd γ , Aᴰ .snd a))
            → point ≡ ((v , (γ , a)) , e')
          point-unique v p e' =
            Σ≡Prop (λ _ → isSet× ((W ⟅ Γ ⟆) .snd) ((W ⟅ A ⟆) .snd) _ _)
              (ΣPathP (gap-unique v p (cong fst e') , refl))

        introZ : ⟨ Γᴰ .fst ⟩ → ⟨ Z ⟩
        introZ γ .fst = W[ ⇒.lda f ] (Γᴰ .snd γ)
        introZ γ .snd u a e = out u γ a e

        intro : Cᴰ [ ⇒.lda f ][ Γᴰ , vert ]
        intro .fst = introZ
        intro .snd = refl

      ×A-hom : ∀ {Δ Γ} {Δᴰ : Cᴰ.ob[ Δ ]} {Γᴰ : Cᴰ.ob[ Γ ]} {γ : M [ Δ , Γ ]}
        → Cᴰ [ γ ][ Δᴰ , Γᴰ ]
        → Cᴰ [ -×A.×aF ⟪ γ ⟫ ][ bpᴰ Δᴰ Aᴰ .fst , bpᴰ Γᴰ Aᴰ .fst ]
      ×A-hom = LRᴰPresheafᴰNotation.×ᴰPᴰ-Fᴰ ((M [-, A ]) , λ c → bp (c , A))
        Cᴰ _ ((Cᴰ [-][-, Aᴰ ]) , λ Γᴰ → bpᴰ Γᴰ Aᴰ) .Functorᴰ.F-homᴰ

    Exponentialᴰ⇒ : Exponentialᴰ Cᴰ (A , λ c → bp (c , A))
      (Aᴰ , λ Γᴰ → bpᴰ Γᴰ Aᴰ) Bᴰ (exps A B)
    Exponentialᴰ⇒ .fst = vert
    Exponentialᴰ⇒ .snd .fst = app
    Exponentialᴰ⇒ .snd .snd Γ Γᴰ .inv f fᴰ = intro fᴰ
    Exponentialᴰ⇒ .snd .snd Γ Γᴰ .rightInv f fᴰ =
      Cᴰ≡ (λ i → Iso.sec (PshIso→Isos ⇒.⇒ue.asPshIso Γ) f i)
        (reind-fst _ (×A-hom (intro fᴰ) Cᴰ.⋆ᴰ app)
          ∙ funExt λ ((v , (γ , a)) , e) →
            cong (fᴰ .fst) (point-unique fᴰ _ γ a _ v refl e))
    Exponentialᴰ⇒ .snd .snd Γ Γᴰ .leftInv g gᴰ =
      Cᴰ≡ (λ i → ret i)
        (funExt λ γ → Z≡
          (cong (λ h → W[ h ] (Γᴰ .snd γ)) ret ∙ sym (funExt⁻ (gᴰ .snd) γ))
          λ u a e e' →
            funExt⁻ actFst (point act u γ a e)
            ∙ H-cong (gᴰ .fst γ) a
                (cong (λ h → W[ -×A.×aF ⟪ h ⟫ ] (gap act u γ a e)) (sym ret)
                  ∙ gapβ₁ act u γ a e)
                _ e')
      where
      ret = Iso.ret (PshIso→Isos ⇒.⇒ue.asPshIso Γ) g
      act = yoRecᴰ (ExponentialᴰSpec Cᴰ (A , λ c → bp (c , A))
        (Aᴰ , λ Γᴰ → bpᴰ Γᴰ Aᴰ) Bᴰ (exps A B)) app .PshHom.N-ob (Γ , Γᴰ , g) gᴰ
      actFst : act .fst ≡ (×A-hom gᴰ Cᴰ.⋆ᴰ app) .fst
      actFst = reind-fst _ (×A-hom gᴰ Cᴰ.⋆ᴰ app)

  AllExponentiableᴰCodomain : AllExponentiableᴰ Cᴰ bp bpᴰ exps
  AllExponentiableᴰCodomain Aᴰ Bᴰ = Exponentialᴰ⇒ Aᴰ Bᴰ
