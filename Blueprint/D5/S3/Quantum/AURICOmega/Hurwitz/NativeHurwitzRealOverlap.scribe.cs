using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Hurwitz;

internal sealed class NativeHurwitzRealOverlapDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/SpinModels/auriclexa2026nativehurwitzhalfgap");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed real overlap under a bilateral unit-quaternion action.",
        H("The interval of signed overlaps"),
        Blocks(Describe.Lean(
            DescribeId.Create("native-hurwitz-real-overlap"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Hurwitz/NativeHurwitzRealOverlap.signed_overlap_interval"),
            H("Scalar products give the center and imaginary norms give the radius"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text("Let α and β be the scalar parts of the two unit factors. On the real unit sphere the signed overlap fills the closed interval centered at αβ with radius sqrt(1 − α²) sqrt(1 − β²). Quaternion conjugation preserves the scalar coordinate and reaches every point on its imaginary sphere. Projecting that sphere onto the second imaginary factor yields the interval.")),
                Paragraph(Text("[Book derivation](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7407651273)"))),
            DescribeRole.Theorem))));
}
