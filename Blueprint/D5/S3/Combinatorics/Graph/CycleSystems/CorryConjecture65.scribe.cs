using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CycleSystems;

internal sealed class CorryCycleSystemsCorryConjecture65Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CycleSystems/CorryConjecture65.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/corry2025cycle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The connected triangular windmill on 49 vertices has strictly more cycle systems than the 49-vertex book.",
        H("A windmill refutes book maximality"),
        Blocks(
            Describe.Lean(DescribeId.Create("corry-maximality"), DeclarationHandle.Create(Prefix + "Conjecture65Maximality"),
                H("The maximality clause"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every n at least three, every finite vertex type of cardinality n and every simple graph on it are quantified. The comparison makes no connectedness assumption on the competing graph."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 6.5"), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The claim conjoins the exact count for the n-vertex book for every n at least three with the maximality clause over all n-vertex simple graphs."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("corry-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation of Conjecture 6.5"), StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The 24-blade triangular windmill is connected and has 49 vertices. Its 276 independent Boolean choices give at least 2^276 = 64^46 cycle systems. The book count at order 49 is 48^46. The strict inequality refutes maximality and hence the conjunction."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("corry-et-al-2025-book-cycle-system-maximality"), ResolutionKind.Refuted))),
        []));
}
