using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MixedPrimarySpectrumDocument : IScribeDocumentDefinition
{
    private const string Source = "D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spectrum of the mixed primary operator at central charge 48",
        H("Spectrum of the mixed primary operator at central charge 48"),
        Blocks(
            Paragraph(Text("Write P and R for the primary spaces of weights three and five. The alternating products B and D map the exterior square of P into P and R, respectively. B* and D* use the determinant form induced by the nondegenerate symmetric complex bilinear form on P. The two projected modes are paired with B and D on decomposable wedges. The two-point inputs are BB* = (104725/8)Id, DD* = 41Id and DB* = 0.")),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-operator-factorizations"),
                DeclarationHandle.Create(Source + "operator_factorizations"),
                H("The commutator and Jacobi defect"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With C = B*B, H = D*D and Φ = −W, the mixed OPE gives the commutator ΦQ for Q = H − (3/8)Id + (2/25)C. The Jacobi defect is Φ(Q − C)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-mixed-eigenspaces"),
                DeclarationHandle.Create(Source + "mixed_eigenspaces"),
                H("Eigenspaces of the mixed operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two adjoint images are complementary to the common kernel. Subtracting (8/104725)B*B and (1/41)D*D from the identity projects onto that kernel. The eigenvalues on the three summands B*P, D*R and ker B ∩ ker D are 8375/8, 325/8 and −3/8. The coordinate formulas exclude any other eigenvalue."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-jacobi-eigenspaces"),
                DeclarationHandle.Create(Source + "jacobi_eigenspaces"),
                H("Eigenspaces of the Jacobi operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtracting C changes the eigenvalue on B*P to −48175/4. The eigenvalues on D*R and the common kernel are 325/8 and −3/8."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-jacobi-four-form-bracket-gram"),
                DeclarationHandle.Create(Source + "bracketGram_eq_jacobiFourForm_polynomial"),
                H("Recovering the bracket Gram operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the normalized Jacobi four-form operator F = −(Q − C), the Ward contractions give C = (8/88941)(F + (325/8)Id)(F − (3/8)Id). The two factors kill the D* image and the common kernel, respectively, and the polynomial acts by 104725/8 on the B* image."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-jacobi-four-form-bracket-sign"),
                DeclarationHandle.Create(Source + "bracket_eq_or_eq_neg_of_jacobiOperator_eq"),
                H("Recovering the primary product up to sign"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two Ward-normalized primary brackets with the same Jacobi operator have equal Gram operators. Their adjoints differ by an isometry T of P. The two cyclic pairings imply that T commutes with the commutator of the first bracket actions. The mixed factorization and invertibility of Q then give commutation with every W(u). In dimension at least three, these identities force T to be scalar, and preservation of the bilinear form forces the scalar to be 1 or −1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-jacobi-full-rank"),
                DeclarationHandle.Create(Source + "jacobi_full_rank_c48"),
                H("Exact Jacobi rank"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each scalar on the exterior-square decomposition is nonzero, so Q − C is injective. The determinant pairing makes Φ injective. For dim P = 42987519 the resulting rank is 923963373393921."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("c48-mixed-primary-weight-five-scalar"),
                DeclarationHandle.Create(Source + "weightFive_scalar_c48"),
                H("The weight-five contraction scalar"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An orthogonal basis of P induces an orthogonal basis of decomposable wedges. Pairing Q and C with each such basis element gives equal diagonal entries. Taking traces in the mixed OPE gives Tr H = (3/8)dim Λ²P + (23/25)(104725/8)dim P. If DD* is scalar, cyclicity and dim R = 8463511703277 force its scalar to be 41."))),
                DescribeRole.Theorem))));
}
