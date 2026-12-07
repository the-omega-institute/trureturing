using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class FastWitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/FastWitness.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree-preserving injective assignments decide the existence of a local edge-moving involution.",
        H("Fast witness"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-fastwitness-mem-injectivechoices"),
                DeclarationHandle.Create(Prefix + "mem_injectiveChoices"),
                H("Mem injective choices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Injective choices satisfying each prescribed list of alternatives occur in the enumerated injective choices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-fastwitness-iso-mem-choices"),
                DeclarationHandle.Create(Prefix + "iso_mem_choices"),
                H("Iso mem choices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The images of an isomorphism lie among the injective degree-preserving choices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-fastwitness-localfast-iff"),
                DeclarationHandle.Create(Prefix + "localFast_iff"),
                H("Local fast iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The finite local-witness test accepts precisely the graphs admitting an involutive automorphism moving every unordered edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-fastwitness-usablefast-iff"),
                DeclarationHandle.Create(Prefix + "usableFast_iff"),
                H("Usable fast iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The test accepts exactly the connected nonisolated graphs within the edge bound that either fit twice in the deficit or have a local edge-moving involution."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-fastwitness-localfast"),
                DeclarationHandle.Create(Prefix + "localFast"),
                H("Local fast"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A finite search among degree-preserving injective assignments for a local edge-moving involution."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-fastwitness-usablefast"),
                DeclarationHandle.Create(Prefix + "usableFast"),
                H("Usable fast"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Check connectivity, full support, the edge bound, and whether two copies fit or a local witness exists."))), DescribeRole.Definition)),
        []));
}
