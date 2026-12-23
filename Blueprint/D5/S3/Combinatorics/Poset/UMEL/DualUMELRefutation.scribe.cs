using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.UMEL;

internal sealed class DualUMELRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/UMEL/DualUMELRefutation";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/coronferronili2025chowpolynomials");
    private static readonly LibraryNoteRef Obstruction =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/alaithan2026elshellable");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dual of an EL-shellable TN-poset need not be UMEL-shellable.",
        H("The converse in Question 8.9 fails"),
        Blocks(
            Describe.Lean(DescribeId.Create("dual-umel-claim"),
                DeclarationHandle.Create(Module + ".claim"),
                H("The proposed converse"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Question),
                Blocks(Paragraph(Text(
                    "The closed Lean claim quantifies over finite bounded graded posets with carriers and linearly ordered label types in Type 0. If P admits an EL cover labeling and is a TN-poset, the claim asserts that its order dual admits a UMEL cover labeling. Finite carriers and the finitely many used cover labels admit renumberings preserving order and equality. The obstruction proof also excludes label types in arbitrary universes."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dual-umel-refutation"),
                DeclarationHandle.Create(Module + ".result"),
                H("The dual of Al Aithan’s Figure 12 gives a counterexample"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Question, Obstruction),
                Blocks(
                    Paragraph(Text(
                        "Take P to be the order dual of S in Al Aithan’s Figure 12. The four coatoms of P cover atoms 123, 345, 456 and 678 respectively. Label the covers from bottom by their atom indices and the covers to top by 1. Give the four ordered triples of middle covers the respective label words (1,1,1), (9,1,1), (9,2,1) and (9,1,1). The interval check gives an EL labeling. The lower Whitney rows are (1,0,0,0), (1,1,0,0), (1,3,1,0) and (1,8,4,1). Every increasing-index minor is nonnegative.")),
                    Paragraph(Text(
                        "Al Aithan’s Claim 5.1 supplies the obstruction on S. The two-chain intervals fix the strict order of the competing first labels. The two forced descending labels above the inner atom must be distinct. If they tied, both would be minimum outgoing labels, contrary to the uniqueness of the minimum outgoing edge for an EL labeling. At one of the two ends of the diagram an earlier bottom label has two descents and a later label has one, contradicting monotonicity."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("coron-ferroni-li-2025-question-8-9-converse"),
                    ResolutionKind.Refuted)))));
}
