using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons;

internal sealed class ChouikhaPentagonRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/chouikha2026cyclicpolygons");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strictly convex noncyclic pentagon exceeds Chouikha's regular pseudo-area ratio.",
        H("The cyclicity indicator for polygons is false"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("chouikha-pentagon-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The proposed implication from noncyclicity"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The display in Section 5, printed page 16, asks whether a noncyclic polygon has "
                    + "ratio at most the regular ratio for the same number of sides. The preceding prose "
                    + "asks whether meeting or exceeding the regular ratio suffices for cyclicity. That "
                    + "would require a noncyclic polygon to have ratio strictly below the regular ratio. "
                    + "Lean formalizes the displayed weak inequality with the restriction to injectively "
                    + "indexed vertices in strictly convex boundary order with either orientation. "
                    + "Cyclicity is the existence of a common center and radius for all Euclidean vertex distances. "
                    + "The ratio uses unsigned shoelace area divided by the pseudo-area from "
                    + "equation (1), and the regular reference is the exact trigonometric "
                    + "expression in equation (2), both on printed page 2."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("chouikha-pentagon-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A pentagon above the regular threshold"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The ordered vertices (−1,−1), (1,−1), (1,1), (0,17/12), (−1,1) "
                    + "satisfy the strict support condition for every directed edge. The first "
                    + "three vertices force squared radius 2 about the origin, and the fourth "
                    + "has squared distance 289/144. The perimeter is 49/6, the unsigned area "
                    + "is 53/12, and the pseudo-area is 125/28. Their ratio is 371/375. "
                    + "Using tan²(π/5) = 5 − 2√5 and √5 < 161/72, the proof bounds the square "
                    + "of the positive regular reference strictly below (371/375)². This strictly "
                    + "convex pentagon is a planar polygon in the sense of the paper. Its strict "
                    + "excess over the regular ratio refutes both formulations in Section 5."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chouikha-2026-cyclicity-indicator"), ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var n = F.Id("n");
        var v = F.Id("v");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var atLeastThree = new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, n);
        var ratioBound = new Formula.Relation(Call("ratio", v),
            FormulaRelationOperator.LessThanOrEqual, Call("regularReference", n));
        var noncyclic = new Formula.Not(Call("Cyclic", v));
        var polygonBound = All("v", Call("Polygon", n),
            Implies(Call("StrictlyConvexBoundary", v), Implies(noncyclic, ratioBound)));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            Seq(Open, All("n", naturals, Implies(atLeastThree, polygonBound)), Close));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
}
