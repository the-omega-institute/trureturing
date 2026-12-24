using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FourPatternIncidenceDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FourPatternIncidence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Classify four minimal weighted threshold rows on at most four mixed patterns.",
        H("Incidence of Four Minimal Threshold Sets"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-pattern-classification"),
            DeclarationHandle.Create(Module + ".classification"),
            H("Five shapes and their possible repeated columns"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let w be integer weights on a finite set of axes and q the signed-score threshold. "
                    + "The four members of M are inclusion-minimal feasible positive sets and every feasible positive set "
                    + "contains a member. Suppose there are at most four mixed membership patterns, counted by b.")),
                Paragraph(Text(
                    "There are exactly four mixed patterns and the all-negative sign vector is infeasible. "
                    + "In some numbering of the four patterns, the induced rows are the singletons, the complements of singletons, "
                    + "a singleton opposite a triangle, a star opposite a triple, or a triangle with a pendant edge. "
                    + "In every numbering each occupied group has positive multiplicity. Two repeated columns are comparable "
                    + "by inclusion of their positive rows. The singleton opposite a triangle and the center of the star "
                    + "each have multiplicity one when the shape is expressed in its respective numbering.")),
                Paragraph(Text(
                    "The threshold test for a coalition gives twice its weight minus the total weight at least q. "
                    + "Equivalently the coalition weight is at least the ceiling of half the sum of q and the total weight. "
                    + "The mixed rows retain inclusion. The Sperner bound forces four groups and the antichain "
                    + "classification leaves six shapes. A singleton or triple forces the other rows to have equal sizes. "
                    + "For four pairs, the two missing edges either meet or are disjoint. Opposite cycle edges and the two diagonals have equal combined weight, ruling out the cycle. An exchange of axes between incomparable repeated "
                    + "patterns forces opposite strict inequalities on the two weights. A partial substitution in the "
                    + "two center cases also forces opposite strict inequalities."))),
            DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(Directory + "MembershipParityFill")),
         DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OddClassBoundaryFill"))]));

    private static Formula Apply(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);

    private static Formula Statement() => Disp(new Formula.Aligned([
        Seq(Apply("MinimalThresholdCover", F.Id("w"), F.Id("q"), F.Id("M")), Sp, Land, Sp,
            Apply("Card", F.Id("M")), Eq, Num(4), Sp, Land, Sp, F.Id("b"), Le, Num(4), Sp, Rightarrow),
        Seq(F.Id("b"), Eq, Num(4), Sp, Land, Sp, Apply("AllNegative", F.Id("w")), Lt, F.Id("q"),
            Sp, Land, Sp, Apply("FiveShapes", F.Id("M"))),
        Seq(Land, Sp, Apply("PositiveMultiplicities", F.Id("M")), Sp, Land, Sp,
            Apply("ComparableRepeats", F.Id("M")), Sp, Land, Sp, Apply("SingletonCenters", F.Id("M")))
    ]));
}
