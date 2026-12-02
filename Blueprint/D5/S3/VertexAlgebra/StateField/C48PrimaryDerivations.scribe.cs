using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48PrimaryDerivationsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vanishing derivations of the c=48 lowest-primary product",
        H("Vanishing derivations of the c=48 lowest-primary product"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("c48-lowest-primary-derivation-zero"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48PrimaryDerivations.primaryDerivation_eq_zero"),
                H("Every complex-linear derivation vanishes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let P be a finite-dimensional complex vector space with a nondegenerate symmetric complex bilinear form s, and let R be a complex vector space with a complex bilinear form t. Write E = ∧²P and let B from E to P and D from E to R be linear. Define B∗ and D∗ by s₂(B∗a,u) = s(a,Bu) and s₂(D∗r,u) = t(r,Du), where s₂ is the determinant form induced by s on E. The Ward contractions are BB∗ = τ Id on P, DD∗ = 41 Id on R, and DB∗ = 0, with τ = 104725/8.")),
                    Paragraph(Text("Assume the cyclic pairing s(B(a∧x),y) = s(a,B(x∧y)) for all a,x,y in P. Define W by W(a∧b)x = s(b,x)a − s(a,x)b and set A(a) = (−W)(B∗a). The mixed commutator hypothesis is [A(a),A(b)] = (−W)T(a∧b) for all a,b, with [A(a),A(b)] = A(a)A(b) − A(b)A(a) and T = (2/25)B∗B + D∗D − (3/8)Id on E.")),
                    Paragraph(Text("If a complex-linear endomorphism Δ of P satisfies the derivation law Δ(B(a∧b)) = B(Δa∧b) + B(a∧Δb) for all a,b, then Δ = 0.")),
                    Paragraph(Text("The determinant pairing and cyclicity identify A(a) with left multiplication by a. For an s-skew endomorphism U, let ℓ_U(a∧b) = s(Ua,b). The rank-one trace formula gives tr(U(−W)(u)) = −2ℓ_U(u), first on decomposable wedges and then on E. Applying it to A(a) and using BB∗ = τ Id gives tr(A(a)A(b)) = −2τ s(a,b). The derivation law gives [Δ,A(a)] = A(Δa), so trace cyclicity and the nonzero trace coefficient force Δ to be s-skew.")),
                    Paragraph(Text("Taking the trace of Δ times the mixed commutator and cycling the factors gives ℓ_Δ ∘ T = τℓ_Δ, where ℓ_Δ denotes the functional for U = Δ. The Ward decomposition splits E into the images of B∗ and D∗ and the common kernel of B and D. The scalar of T on these summands is respectively 8375/8, 325/8, and −3/8. Each differs from τ, so division by the three shifted scalars makes T − τ Id surjective. Thus ℓ_Δ vanishes, and nondegeneracy of s gives Δ = 0."))),
                DescribeRole.Theorem))));
}
