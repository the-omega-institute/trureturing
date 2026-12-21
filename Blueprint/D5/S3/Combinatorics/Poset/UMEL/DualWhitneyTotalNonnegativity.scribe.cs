using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.UMEL;

internal sealed class DualWhitneyTotalNonnegativityDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/coronferronili2025chowpolynomials");
    private static readonly LibraryNoteRef TN =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/brandensaudmaialeite2025totallynonnegative");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dual of a UMEL-shellable poset has a totally nonnegative Whitney matrix.",
        H("UMEL-shellability implies total nonnegativity of the dual Whitney matrix"),
        Blocks(Describe.Lean(DescribeId.Create("umel-dual-tn"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Poset/UMEL/DualWhitneyTotalNonnegativity.umel_dual_tn"),
            H("Forward implication of Question 8.9"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Question, TN),
            Blocks(
                Paragraph(Text(
                    "Let P be a finite bounded graded poset admitting a UMEL cover labeling by a linearly ordered set. Its order dual, graded by the height of P minus the original rank, is lower rank uniform and its lower Whitney matrix has nonnegative minors of every size.")),
                Paragraph(Text(
                    "Column r of the path network records the distinct outgoing labels at rank r. A cover with one-based index i leaves at height i−1 and lands at the number of strict descents. Its weight is the number of covers carrying index i. The next index must exceed that landing height, which allows equal consecutive labels in the original ordering. Counting paths agrees with counting rising saturated chains. EL uniqueness counts one chain per endpoint.")),
                Paragraph(Text(
                    "For paths from height zero in their source columns to the top of their sink columns, monotonicity of descent counts forces a shared vertex when strictly ordered source columns have oppositely ordered sink columns. The signed weighted Lindström–Gessel–Viennot formula then expresses each minor as a sum of nonnegative weights of identity matchings. Reverse both rank axes to obtain the lower Whitney matrix of the order dual. Reversing both selected index lists preserves the minor determinant.")),
                Paragraph(Text(
                    "For the lattice of flats of a matroid in Question 8.8, the same implication applies whenever the lattice is UMEL-shellable."))),
            DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("coron-ferroni-li-2025-question-8-9-forward"),
                    ResolutionKind.Proved)))));
}
