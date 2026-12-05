using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1212RecurrenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1212Recurrence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The crossing-profile recurrence",
        H("The crossing-profile recurrence"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("decompose"),
                DeclarationHandle.Create(Module + ".decompose"),
                H("decompose"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("At fixed positive output rank, the number s of minima determines the reduced length n − s. The two inverses recover a primitive or empty parent with exact alphabet one rank smaller. Its degree is n − s for a gap move and n − s − 1 for a split."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("weight-recurrence"),
                DeclarationHandle.Create(Module + ".weight_recurrence"),
                H("weight recurrence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("In positive degree n the weight of a target profile is the sum of smaller profile weights, once for each gap and split move with the prescribed target degree and profile. The sum groups moves by their positive number s of new minima. Both transitions act on the parent array and the mask or split data."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("seed-weight"),
                DeclarationHandle.Create(Module + ".seed_weight"),
                H("seed weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The unique degree-zero profile is identically zero and has weight one. Its word has empty exact support."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("primitive-count-fibers"),
                DeclarationHandle.Create(Module + ".primitive_count_fibers"),
                H("primitive count fibers"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The total primitive count at positive degree is the sum of the profile weights. The empty word belongs to the augmented recursive class, so the primitive species has zero structures in degree zero."))),
                DescribeRole.Theorem))));
}
