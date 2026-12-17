using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroDivisor;

internal sealed class AlvirConjectureElevenDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/ZeroDivisor/AlvirConjectureEleven";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/alvir2015zerodivisor");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two products of prime fields refute Alvir’s Conjecture 11.",
        H("Alvir’s Conjecture 11"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("alvir-conjecture-eleven-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The conjecture"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("For any two commutative rings, the conjecture equates isomorphism of their ordinary zero-divisor graphs with the conjunction of compressed graph isomorphism and equality of the cardinalities of the complements of all zero-divisors. The ordinary graph uses actual nonzero ring elements with a nonzero annihilator. The compressed graph uses their annihilator-equality classes. Edges in both simple graphs join distinct vertices whose representatives multiply to zero. Cardinalities allow infinite rings."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("alvir-conjecture-eleven-result"),
                DeclarationHandle.Create(Module + ".result"),
                H("Refutation by products of two fields"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In a product of two fields, each nonzero zero-divisor lies on exactly one coordinate axis. Each axis gives one annihilator class. The two classes are adjacent, giving an isomorphism to the two-vertex complete graph for each product.")),
                    Paragraph(Text("The Type 0 instance of the conjecture is refuted by the products below. Any instance of the conjecture in a pair of carrier universes implies the Type 0 statement by lifting both rings. The ring equivalences preserve ordinary adjacency, annihilator equality, compressed adjacency, and the cardinalities of the complements.")),
                    Paragraph(Text("The fields of sizes 3 and 7 give 8 ordinary vertices. The fields of sizes 2 and 13 give 13 ordinary vertices. In both products exactly 12 elements have both coordinates nonzero, so the complements of the zero-divisor sets have the same cardinality. The two compressed graphs are isomorphic through the single edge, while the different ordinary vertex counts rule out ordinary graph isomorphism."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alvir-2015-conjecture-11"),
                    ResolutionKind.Refuted)))));
}
