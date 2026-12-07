using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.AbsolutePPT;

internal sealed class SeparablePartialTransposeDocument : IScribeDocumentDefinition
{
    private static LibraryNoteRef Peres => LibraryNoteRef.Create("D5/L/Resource/peres1996separability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positivity of the second-factor partial transpose on the finite separable cone.",
        H("Partial transpose of separable matrices"),
        Blocks(
            Describe.Lean(DescribeId.Create("separable-cone-partial-transpose-positive"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/AbsolutePPT/SeparablePartialTranspose.separableCone_partialTranspose_posSemidef"),
                H("Separable matrices have positive partial transpose"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Peres),
                Blocks(Paragraph(Text("In any finite local dimensions, transposing the second factor sends each Kronecker product of two positive semidefinite complex matrices to the product of the first matrix and the transpose of the second. Transpose preserves positive semidefiniteness, and finite sums preserve it as well. The proof uses the separable cone with arbitrary trace. Peres gives the first-factor version for density matrices in equations (1)–(3) and (6)."))),
                DescribeRole.Theorem))));
}
