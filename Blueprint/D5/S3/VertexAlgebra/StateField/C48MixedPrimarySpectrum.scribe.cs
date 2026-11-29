using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.StateField;

internal sealed class C48MixedPrimarySpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reconstructing the c=48 primary bracket",
        H("Reconstructing the c=48 primary bracket"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("c48-jacobi-four-form-bracket-sign"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.bracket_eq_or_eq_neg_of_jacobiOperator_eq"),
                H("The primary product is determined up to sign"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("On the same finite-dimensional weight-three primary space P with a nondegenerate symmetric complex bilinear form, let two alternating brackets have the Ward contractions and cyclic pairings in the Lean statement. Assume dim P is at least three and the first bracket action satisfies the mixed commutator identity. If the two Jacobi operators agree, then the two brackets differ by at most an overall sign. The normalized Jacobi four-form operator is the negative of the Jacobi operator used in the statement.")),
                    Paragraph(Text("For the normalized four-form operator F, the Ward contractions recover the bracket Gram operator as (8/88941)(F + (325/8)Id)(F − (3/8)Id). Equal Gram operators give an isometry T relating the two adjoints. The cyclic pairings make T commute with the commutator of the first bracket actions. The mixed operator is invertible on the two adjoint images and the common kernel, so the commutator identity gives commutation with every wedge action. In dimension at least three this forces T to be scalar, and preservation of the bilinear form gives the two possible signs."))),
                DescribeRole.Theorem))));
}
