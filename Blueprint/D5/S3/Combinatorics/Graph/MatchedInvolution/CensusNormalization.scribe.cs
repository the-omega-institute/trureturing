using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusNormalizationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusNormalization.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every involution on n vertices is conjugate to one exchanging the first k adjacent pairs and fixing the remaining vertices, with twice k at most n.",
        H("Normal form for an involution"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusnormalization-exists-normal-conjugacy"),
                DeclarationHandle.Create(Prefix + "exists_normal_conjugacy"),
                H("Normal form for an involution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every involution on n vertices is conjugate to one exchanging the first k adjacent pairs and fixing the remaining vertices, with twice k at most n."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusnormalization-act"),
                DeclarationHandle.Create(Prefix + "act"),
                H("Act"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Exchange adjacent pairs among the first twice k vertices and fix the rest."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-censusnormalization-act-involutive"),
                DeclarationHandle.Create(Prefix + "act_involutive"),
                H("Act involutive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normal action is involutive when twice k is at most n."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusnormalization-normalperm"),
                DeclarationHandle.Create(Prefix + "normalPerm"),
                H("Normal perm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The normal action defines a permutation because it is its own inverse."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-censusnormalization-act-ne-iff"),
                DeclarationHandle.Create(Prefix + "act_ne_iff"),
                H("Act ne iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The vertices moved by the normal action are precisely those below twice k."))), DescribeRole.Theorem)),
        []));
}
