using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class Klein64OctantHalfRetentionDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026klein64halffixedframes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-sector classification enumerates the fixed points on the actual eight labeled slots.",
        H("Twelve rational octant-invariant fixed densities"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("twelve-fixed-densities"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/HalfRetention.twelve_fixed_frames"),
                H("Exactly twelve labeled fixed densities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For retention one half, a real eight-slot matrix is a positive semidefinite invariant density fixed by the normalized square precisely when it is the physical reconstruction of one unique entry in the table of twelve pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rational-reconstruction"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/HalfRetention.all_fixed_frames_rational"),
                H("Unique rational reconstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("A real eight-slot matrix is a positive semidefinite density invariant under simultaneous vertex permutations and fixed by the half-retention square exactly when its entries equal the real casts of the rational reconstruction at a unique table index."))),
                DescribeRole.Theorem))));
}
