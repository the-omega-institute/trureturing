using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset;

internal sealed class MitrovicConjectureFiveOneRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/mitrovic2025linearfunctionposet");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mitrović’s Conjecture 5.1 fails on the increasing listing of two descending parity chains.",
        H("A five-element counterexample to Mitrović’s Conjecture 5.1"),
        Blocks(
            Describe.Lean(DescribeId.Create("mitrovic-5-1-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The conjecture for reversing listings"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "A listing labels every element of a finite poset by its position. Transporting the order along this bijection preserves comparability at every pair of positions and gives a partial order on the indices with the identity listing.")),
                    Paragraph(Text(
                        "A set of internal borders partitions the listing into consecutive blocks. Two positions belong to the same block exactly when they lie on the same side of each chosen border. The listing restricted to each block is a bijection onto its induced subposet. Compatibility requires every restricted listing to be a linear extension, so each pair in which a later element lies below an earlier one must have a border between the two positions.")),
                    Paragraph(Text(
                        "A listing is reversing when every internal border occurs in an inclusion-minimal compatible set. Each compatible set T contributes the sign (−1) raised to the number of internal borders missing from T. The conjecture asserts that the sum of these signs is nonzero for every reversing listing."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("mitrovic-5-1-refutation"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Two descending chains give a reversing listing with zero Euler character"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Use the disjoint chains 5 < 3 < 1 and 4 < 2 and list the labels as (1, 2, 3, 4, 5). With one-based numbering of borders, reversed pairs at distance two require hits on {1, 2}, {2, 3}, and {3, 4}. The remaining reversed pair (1, 5) requires a hit on all four borders taken as an interval, which any set meeting those three requirements already achieves.")),
                    Paragraph(Text(
                        "The inclusion-minimal compatible sets are {1, 3}, {2, 3}, and {2, 4}. Their union contains every border. The compatible family consists of these three pairs, all four triples, and the full set. Their signed contributions add to 3 − 4 + 1 = 0."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mitrovic-2025-conjecture-5-1"),
                    ResolutionKind.Refuted)))));
}
