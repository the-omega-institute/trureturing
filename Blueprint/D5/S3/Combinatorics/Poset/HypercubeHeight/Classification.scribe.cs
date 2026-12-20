using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.HypercubeHeight;

internal sealed class HypercubeHeightClassificationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Poset/HypercubeHeight/Classification";
    private static readonly LibraryNoteRef HeightSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/flidr2025optimal");
    private static readonly LibraryNoteRef DimensionSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/bastide2025cube");
    private static readonly LibraryNoteRef TrotterSource =
        LibraryNoteRef.Create("D5/L/Combinatorics/trotter1975embedding");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Owner, "Extremal hypercube-height", "evidence-not-specified-by-formal-manifest"),
        H("Extremal hypercube-height"),
        Blocks(
            Describe.Lean(DescribeId.Create("question-six"),
                DeclarationHandle.Create(Owner + ".question6"),
                H("Classification at height one below cardinality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(HeightSource, DimensionSource, TrotterSource),
                Blocks(Paragraph(Text("For every nonempty finite poset P, h*(P) = |P| − 1 if and only if P is order-isomorphic to an ordinal sum of a possibly empty list of blocks followed by one terminal. The blocks are A₃, A₄, C₂ disjoint from A₂, and Lₘ = Cₘ₋₁ disjoint from a singleton for m ≥ 2. The terminal is a chain with at least one point or Lₘ for m ≥ 2. If the poset has a greatest element, split off a nonempty chain suffix whose remainder has no greatest element and may be empty. Otherwise its height is at most its 2-dimension minus one, which forces extremal 2-dimension in the equality case. The possible last block heights are 1, 1, 2 and m − 1, in the order listed. Thus only Lₘ qualifies as a terminal in the branch without a greatest element. Conversely each permitted terminal has the required height and the prefix adds its full cardinality."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("flidr-ivan-jaffe-2025-extremal-hypercube-height"), ResolutionKind.Proved)))));
}
