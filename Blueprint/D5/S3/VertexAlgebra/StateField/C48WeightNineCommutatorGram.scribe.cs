using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48WeightNineCommutatorGramDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48WeightNineCommutatorGram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The conditional weight-nine Casimir commutator Gram",
        H("The conditional weight-nine Casimir commutator Gram"),
        Blocks(
            Paragraph(Text("Work over ℂ with a state-field vertex algebra on V, a compatible grading G, a vector ω, and an ambient complex bilinear form B. Write Pₙ for the grade-n states of L₀ eigenvalue n killed by all positive Virasoro modes of ω, and iₙ for their inclusion into grade n. Supply a finite basis of P₃ indexed by a type with decidable equality and cardinality 42,987,519, and assume B restricted to P₃ is nondegenerate. Take K to be the negative of the weight-twelve repository Casimir residual formed from that basis and pairing, and assume K belongs to P₁₂.")),
            Paragraph(Text("Supply complex linear maps π₃ and π₉ from grades three and nine into their primary spaces. For k = 0,…,5, put r = 22−2k and supply π(k) from grade r into Pᵣ. Let F = π₉ K₍₅₎ i₃ and A = π₃ K₍₁₇₎ i₉, where K₍ⱼ₎ is ordinary mode j of K. For x = 0,…,5, let t = x+1 and Q(x) = π₃ [K₍₁₁₊ₜ₎, K₍₁₁₋ₜ₎] i₃, with the term through grade 3+t first. Write L(k) for the compression to P₃, via i₃ and π₃, of the zero mode of π(k)(K₍₂₃₋ᵣ₎K). Thus L(4) and L(5) are the weight-fourteen and weight-twelve channels.")),
            Describe.Lean(DescribeId.Create("c48-weight-nine-commutator-ward-readouts"),
                DeclarationHandle.Create(Source + "CommutatorWardReadouts"),
                H("Ward and commutator readout hypotheses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Set ν = 46764556031250/230351 and μ = 392718750/83156711. Assume B(K,K) = ν. On the corresponding grades and primaries assume B(π₃z,a) = B(z,a), B(p,π₉z) = B(p,z), and B(π(k)z,p) = B(z,p). On all ambient u and z assume B(K₍₁₇₎u,z) = B(u,K₍₅₎z).")),
                    Paragraph(Text("Supply vacuum readouts v(x) and coefficients c(k,j) with all indices in {0,…,5}. Write I for the identity of P₃ and mⱼ(x) = (x+1)^(2j+1)/(2j+1)!. Assume Q(x) = νv(x)I + ∑ₖ(∑ⱼ c(k,j)mⱼ(x))L(k) at each offset, c(k,k) = 1, and c(k,j) = 0 for k < j. Assume there exist complex a and b with 1200a+72b = 156, 72a+72b = 24, and c(5,4) = 1925/(11·10) − 6·65/10 + 156a+15b. For w = (−216,261,−164,60,−12,1), assume ∑ₓ w(x)v(x) = 2027/2262501. Assume L(5) is a scalar multiple of I and the trace of L(4) on P₃ is zero.")),
                    Paragraph(Text("In increasing offset order, let d = (24, 7312/25, 302769/125, 6442158003/418900, 419012165231/5236250, 67977320631927289/190949530000). Assume Q(x) = μ²d(x)I for x < 5 and Q(5) = μ²d(5)I + A∘F."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("c48-weight-nine-commutator-projected-gram"),
                DeclarationHandle.Create(Source + "ProjectedCasimirGram"),
                H("The projected Casimir Gram identities"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Put λ = 378384515625/1075772. The conclusions are L(4) = 0, A∘F = λI, and B(Fa,Fb) = λB(a,b) for every a and b in P₃. The map F is injective and the restriction of B to its range in P₉ is nondegenerate in both arguments."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("c48-weight-nine-commutator-gram"),
                DeclarationHandle.Create(Source + "projectedCasimirFive_gram_of_commutator_ward"),
                H("Six ordinary commutators determine the projected Gram"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For the stated Casimir residual and basis, the Ward and commutator readout hypotheses imply all five projected Gram conclusions. The level-two equations give c(5,4) = 0. The row (84,−96,54,−16,2,0) reads off twice the normalized ninth coefficient plus the normalized eleventh coefficient. Its zero weight at offset six leaves a scalar readout. Since L(5) is scalar, L(4) is scalar too, and its zero trace in dimension 42,987,519 forces L(4) = 0.")),
                    Paragraph(Text("The row w reads off minus twice the normalized ninth coefficient and has weight one at offset six. The vanishing of L(4) and c(5,4) removes all primary channels from this row. It gives the scalar ν·(2027/2262501) − μ²∑ₓ w(x)d(x) = λ. The grade-three and grade-nine pairing identities and mode adjunction transfer A∘F = λI to the bilinear identity for F. Nondegeneracy on P₃ and λ ≠ 0 then give injectivity and nondegeneracy on the range.")),
                    Paragraph(Text("Realizing the supplied Ward and readout hypotheses in an extremal central-charge-48 vertex operator algebra remains open."))), DescribeRole.Theorem))));
}
