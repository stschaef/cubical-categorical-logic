{-# OPTIONS --lossy-unification #-}
module Cubical.Categories.Displayed.Limits.InitialAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism

open import Cubical.Data.Unit
open import Cubical.Data.Sigma

open import Cubical.Categories.Category
open import Cubical.Categories.Functor
open import Cubical.Categories.Instances.Fiber
open import Cubical.Categories.Instances.TotalCategory
open import Cubical.Categories.Instances.TotalCategory.Properties
open import Cubical.Categories.Limits.Terminal.More
open import Cubical.Categories.Presheaf.Representable
open import Cubical.Categories.Presheaf.Morphism.Alt
open import Cubical.Categories.Displayed.Base
open import Cubical.Categories.Displayed.Functor
open import Cubical.Categories.Displayed.Instances.StructureOver.Base
open import Cubical.Categories.Displayed.Instances.TotalCategory
open import Cubical.Categories.Displayed.Instances.Reindex.Eq.Base
  using (module EqReindex)
open import Cubical.Categories.Displayed.Instances.FunctorAlgebras
open import Cubical.Categories.Displayed.Instances.FunctorCoalgebras
open import Cubical.Categories.Displayed.Presheaf.Uncurried.UniversalProperties
open import Cubical.Categories.Displayed.Presheaf.Uncurried.Fibration

import Cubical.Data.Equality as Eq

private
  variable
    ℓC ℓC' ℓCᴰ ℓCᴰ' : Level

open Functorᴰ

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {F : Functor C C}
  (Fᴰ : Functorᴰ F Cᴰ Cᴰ)
  where
  private
    module C = Category C
    module F = Functor F
    module Cᴰ = Fibers Cᴰ

  Carriersᴰ : Categoryᴰ (ALG F) ℓCᴰ ℓCᴰ'
  Carriersᴰ = EqReindex.reindex Cᴰ Fst Eq.refl (λ _ _ → Eq.refl)

  private
    module Carriersᴰ = Fibers Carriersᴰ

  AlgStructureOverᴰ : StructureOver (∫C Carriersᴰ) ℓCᴰ' ℓCᴰ'
  AlgStructureOverᴰ .StructureOver.ob[_] ((A , α) , Aᴰ) =
    Cᴰ [ α ][ Fᴰ .F-obᴰ Aᴰ , Aᴰ ]
  AlgStructureOverᴰ .StructureOver.Hom[_][_,_]
    {(A , α) , Aᴰ} {(B , β) , Bᴰ} ((h , sq) , hᴰ) αᴰ βᴰ =
    (αᴰ Cᴰ.⋆ᴰ hᴰ) Cᴰ.≡[ sq ] (Fᴰ .F-homᴰ hᴰ Cᴰ.⋆ᴰ βᴰ)
  AlgStructureOverᴰ .StructureOver.idᴰ =
    Cᴰ.rectify $ Cᴰ.≡out $
      Cᴰ.⋆IdR _
      ∙ sym (Cᴰ.⋆IdL _)
      ∙ Cᴰ.⟨ sym (Cᴰ.≡in (Fᴰ .F-idᴰ)) ⟩⋆⟨⟩
  AlgStructureOverᴰ .StructureOver._⋆ᴰ_
    {f = (_ , _) , hᴰ} {g = (_ , _) , kᴰ} pf pg =
    Cᴰ.rectify $ Cᴰ.≡out $
      sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ Cᴰ.≡in pf ⟩⋆⟨⟩
      ∙ Cᴰ.⋆Assoc _ _ _
      ∙ Cᴰ.⟨⟩⋆⟨ Cᴰ.≡in pg ⟩
      ∙ sym (Cᴰ.⋆Assoc _ _ _)
      ∙ Cᴰ.⟨ sym (Cᴰ.≡in (Fᴰ .F-seqᴰ hᴰ kᴰ)) ⟩⋆⟨⟩
  AlgStructureOverᴰ .StructureOver.isPropHomᴰ =
    isOfHLevelPathP' 1 Cᴰ.isSetHomᴰ _ _

  AlgebrasOver : Categoryᴰ (ALG F) (ℓ-max ℓCᴰ ℓCᴰ') (ℓ-max ℓCᴰ' ℓCᴰ')
  AlgebrasOver = ∫Cᴰ Carriersᴰ (StructureOver→Catᴰ AlgStructureOverᴰ)

  InitialAlgebraᴰ : InitialAlgebra F → Type _
  InitialAlgebraᴰ = Initialᴰ AlgebrasOver

  InitialAlgebraⱽ : Algebra F → Type _
  InitialAlgebraⱽ = Initialⱽ AlgebrasOver

  InitialAlgebraⱽ→ᴰ : (μF : InitialAlgebra F)
    → InitialAlgebraⱽ (μF .UniversalElement.vertex) → InitialAlgebraᴰ μF
  InitialAlgebraⱽ→ᴰ = Terminalⱽ→ᴰ (AlgebrasOver ^opᴰ)

  VerticalInitialAlgebra : InitialAlgebra F → Type _
  VerticalInitialAlgebra μF =
    Initial' (Fibers.v[_] AlgebrasOver (μF .UniversalElement.vertex))

  private
    module AlgOver = Fibers AlgebrasOver

    AlgOver-∫≡ : ∀ {A B} {Aᴰ : AlgOver.ob[ A ]} {Bᴰ : AlgOver.ob[ B ]}
      {h h' : ALG F [ A , B ]}
      {hᴰ : AlgebrasOver [ h ][ Aᴰ , Bᴰ ]}
      {h'ᴰ : AlgebrasOver [ h' ][ Aᴰ , Bᴰ ]}
      → hᴰ .fst Cᴰ.∫≡ h'ᴰ .fst
      → hᴰ AlgOver.∫≡ h'ᴰ
    AlgOver-∫≡ e = ΣPathP
      ( ΣPathPProp (λ _ → C.isSetHom _ _) (cong fst e)
      , ΣPathPProp (λ _ → isOfHLevelPathP' 1 Cᴰ.isSetHomᴰ _ _) (cong snd e))

  module _ (lifts : isFibration Cᴰ) (μF : InitialAlgebra F)
    (μⱽ : VerticalInitialAlgebra μF)
    where
    private
      μ = μF .UniversalElement.vertex
      module μⱽ = InitialNotation μⱽ

      module _ {B : Algebra F} (Bᴰ : AlgOver.ob[ B ]) (f : ALG F [ μ , B ])
        where
        f*Bᴰ = lifts (Bᴰ .fst) _ (f .fst)
        module L = CartesianLiftNotation Cᴰ f*Bᴰ

        π : Cᴰ [ f .fst ][ f*Bᴰ .fst , Bᴰ .fst ]
        π = Cᴰ.reind (C.⋆IdL _) L.πⱽ

        pull : AlgOver.ob[ μ ]
        pull .fst = f*Bᴰ .fst
        pull .snd =
          L.introᴰ (Cᴰ.reind (sym (f .snd)) (Fᴰ .F-homᴰ π Cᴰ.⋆ᴰ Bᴰ .snd))

        σπ : (pull .snd Cᴰ.⋆ᴰ L.πⱽ) Cᴰ.∫≡ (Fᴰ .F-homᴰ π Cᴰ.⋆ᴰ Bᴰ .snd)
        σπ = L.βᴰ' _ ∙ sym (Cᴰ.reind-filler _)

        πAlg : AlgebrasOver [ f ][ pull , Bᴰ ]
        πAlg .fst = π
        πAlg .snd =
          Cᴰ.rectify $ Cᴰ.≡out $ Cᴰ.⟨⟩⋆⟨ sym (Cᴰ.reind-filler _) ⟩ ∙ σπ

        πⱽ-cancel : ∀ {Γ} {Γᴰ : Cᴰ.ob[ Γ ]} {g g' : C [ Γ , μ .fst ]}
          {gᴰ : Cᴰ [ g ][ Γᴰ , f*Bᴰ .fst ]} {g'ᴰ : Cᴰ [ g' ][ Γᴰ , f*Bᴰ .fst ]}
          → g ≡ g'
          → (gᴰ Cᴰ.⋆ᴰ L.πⱽ) Cᴰ.∫≡ (g'ᴰ Cᴰ.⋆ᴰ L.πⱽ)
          → gᴰ Cᴰ.∫≡ g'ᴰ
        πⱽ-cancel q p =
          L.extensionalityᴰ q (L.⋆πⱽ≡⋆ᴰπⱽ _ ∙ p ∙ sym (L.⋆πⱽ≡⋆ᴰπⱽ _))

        fold : AlgebrasOver [ f ][ μⱽ.𝟘 , Bᴰ ]
        fold =
          AlgOver.reind (ALG F .Category.⋆IdL f) (μⱽ.absurd AlgOver.⋆ᴰ πAlg)

        module _ (gᴰ : AlgebrasOver [ f ][ μⱽ.𝟘 , Bᴰ ]) where
          g₀ : Cᴰ.v[ μ .fst ] [ μⱽ.𝟘 .fst , f*Bᴰ .fst ]
          g₀ = L.introᴰ (Cᴰ.reind (sym (C.⋆IdL _)) (gᴰ .fst))

          gⱽπ : (g₀ Cᴰ.⋆ᴰ L.πⱽ) Cᴰ.∫≡ gᴰ .fst
          gⱽπ = L.βᴰ' _ ∙ sym (Cᴰ.reind-filler _)

          gⱽ : AlgOver.v[ μ ] [ μⱽ.𝟘 , pull ]
          gⱽ .fst = g₀
          gⱽ .snd = Cᴰ.rectify $ Cᴰ.≡out $ πⱽ-cancel (ALG F .Category.id .snd) $
            Cᴰ.⋆Assoc _ _ _
            ∙ Cᴰ.⟨⟩⋆⟨ gⱽπ ⟩
            ∙ Cᴰ.≡in (gᴰ .snd)
            ∙ Cᴰ.⟨ cong (Functor.F-hom (∫F Fᴰ))
                (sym gⱽπ ∙ Cᴰ.⟨⟩⋆⟨ Cᴰ.reind-filler _ ⟩) ⟩⋆⟨⟩
            ∙ Cᴰ.⟨ Functor.F-seq (∫F Fᴰ) _ _ ⟩⋆⟨⟩
            ∙ Cᴰ.⋆Assoc _ _ _
            ∙ Cᴰ.⟨⟩⋆⟨ sym σπ ⟩
            ∙ sym (Cᴰ.⋆Assoc _ _ _)

          fold-unique : fold ≡ gᴰ
          fold-unique = AlgOver.rectify $ AlgOver.≡out $
            sym (AlgOver.reind-filler _)
            ∙ AlgOver.⟨ AlgOver.≡in {pth = refl}
                (μⱽ.𝟘extensionality {f = μⱽ.absurd} {g = gⱽ}) ⟩⋆⟨⟩
            ∙ AlgOver-∫≡ (Cᴰ.⟨⟩⋆⟨ sym (Cᴰ.reind-filler _) ⟩ ∙ gⱽπ)

    VerticalInitialAlgebra→InitialAlgebraⱽ :
      InitialAlgebraⱽ (μF .UniversalElement.vertex)
    VerticalInitialAlgebra→InitialAlgebraⱽ .fst = μⱽ.𝟘
    VerticalInitialAlgebra→InitialAlgebraⱽ .snd = Isos→PshIso
      (λ (_ , Bᴰ , f) →
        iso (λ _ → tt) (λ _ → fold Bᴰ f) (λ _ → refl) (fold-unique Bᴰ f))
      (λ _ _ _ _ → refl)

    VerticalInitialAlgebra→InitialAlgebraᴰ : InitialAlgebraᴰ μF
    VerticalInitialAlgebra→InitialAlgebraᴰ =
      InitialAlgebraⱽ→ᴰ μF VerticalInitialAlgebra→InitialAlgebraⱽ

module _ {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'} {F : Functor C C}
  (Fᴰ : Functorᴰ F Cᴰ Cᴰ)
  where
  CoalgebrasOver : Categoryᴰ (ALG (F ^opF)) (ℓ-max ℓCᴰ ℓCᴰ') (ℓ-max ℓCᴰ' ℓCᴰ')
  CoalgebrasOver = AlgebrasOver (Fᴰ ^opFᴰ)

  TerminalCoalgebraᴰ : TerminalCoalgebra F → Type _
  TerminalCoalgebraᴰ = InitialAlgebraᴰ (Fᴰ ^opFᴰ)

  TerminalCoalgebraⱽ : Algebra (F ^opF) → Type _
  TerminalCoalgebraⱽ = InitialAlgebraⱽ (Fᴰ ^opFᴰ)

  TerminalCoalgebraⱽ→ᴰ : (νF : TerminalCoalgebra F)
    → TerminalCoalgebraⱽ (νF .UniversalElement.vertex) → TerminalCoalgebraᴰ νF
  TerminalCoalgebraⱽ→ᴰ = InitialAlgebraⱽ→ᴰ (Fᴰ ^opFᴰ)

module InitialAlgebraᴰNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {F : Functor C C} {Fᴰ : Functorᴰ F Cᴰ Cᴰ}
  (μF : InitialAlgebra F) (μFᴰ : InitialAlgebraᴰ Fᴰ μF)
  where
  private
    module μF = InitialAlgebraNotation μF
    module μFᴰ = TerminalᴰNotation (AlgebrasOver Fᴰ ^opᴰ) μFᴰ

  carrierᴰ : Categoryᴰ.ob[_] Cᴰ μF.μF-carrier
  carrierᴰ = μFᴰ.vertexᴰ .fst

  rollᴰ : Cᴰ [ μF.in-alg ][ Fᴰ .F-obᴰ carrierᴰ , carrierᴰ ]
  rollᴰ = μFᴰ.vertexᴰ .snd

  foldᴰ : ∀ {B} (Bᴰ : Categoryᴰ.ob[_] (AlgebrasOver Fᴰ) B)
    → AlgebrasOver Fᴰ [ μF.fold B ][ μFᴰ.vertexᴰ , Bᴰ ]
  foldᴰ Bᴰ = μFᴰ.introᴰ {Γᴰ = Bᴰ} _

  foldᴰ-unique = μFᴰ.∫ηᴰ

module InitialAlgebraⱽNotation {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {F : Functor C C} {Fᴰ : Functorᴰ F Cᴰ Cᴰ}
  {μ : Algebra F} (μⱽ : InitialAlgebraⱽ Fᴰ μ)
  where
  carrierⱽ : Categoryᴰ.ob[_] Cᴰ (μ .fst)
  carrierⱽ = μⱽ .fst .fst

  rollⱽ : Cᴰ [ μ .snd ][ Fᴰ .F-obᴰ carrierⱽ , carrierⱽ ]
  rollⱽ = μⱽ .fst .snd

  foldⱽ : ∀ {B} {Bᴰ : Categoryᴰ.ob[_] (AlgebrasOver Fᴰ) B} (f : ALG F [ μ , B ])
    → AlgebrasOver Fᴰ [ f ][ μⱽ .fst , Bᴰ ]
  foldⱽ f = μⱽ .snd .PshIso.nIso (_ , _ , f) .fst _

  foldⱽ-unique : ∀ {B} {Bᴰ : Categoryᴰ.ob[_] (AlgebrasOver Fᴰ) B}
    {f : ALG F [ μ , B ]}
    (gᴰ : AlgebrasOver Fᴰ [ f ][ μⱽ .fst , Bᴰ ])
    → gᴰ ≡ foldⱽ f
  foldⱽ-unique gᴰ = sym (μⱽ .snd .PshIso.nIso (_ , _ , _) .snd .snd gᴰ)

module TerminalCoalgebraᴰNotation
  {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {F : Functor C C} {Fᴰ : Functorᴰ F Cᴰ Cᴰ}
  (νF : TerminalCoalgebra F) (νFᴰ : TerminalCoalgebraᴰ Fᴰ νF)
  where
  open InitialAlgebraᴰNotation {Fᴰ = Fᴰ ^opFᴰ} νF νFᴰ public
    renaming (rollᴰ to outᴰ ; foldᴰ to unfoldᴰ ; foldᴰ-unique to unfoldᴰ-unique)

module TerminalCoalgebraⱽNotation
  {C : Category ℓC ℓC'} {Cᴰ : Categoryᴰ C ℓCᴰ ℓCᴰ'}
  {F : Functor C C} {Fᴰ : Functorᴰ F Cᴰ Cᴰ}
  {ν : Algebra (F ^opF)} (νⱽ : TerminalCoalgebraⱽ Fᴰ ν)
  where
  open InitialAlgebraⱽNotation {Fᴰ = Fᴰ ^opFᴰ} νⱽ public
    renaming (rollⱽ to outⱽ ; foldⱽ to unfoldⱽ ; foldⱽ-unique to unfoldⱽ-unique)
