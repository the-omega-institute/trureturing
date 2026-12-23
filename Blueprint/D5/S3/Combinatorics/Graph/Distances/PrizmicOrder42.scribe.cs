using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class PrizmicOrder42Document : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/prizmic2026wienerregular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every cubic order-42 Wiener minimizer has diameter at most 6. The finite row of Question 7.1 follows using the published diameter-four exclusion.",
        H("Prizmic Question 7.1 at cubic order 42"),
        Blocks(
            Node("minimizer", "Wiener minimizer", "IsWienerMinimizer", "A graph is a global Wiener minimizer when it belongs to InClass and its Wiener index is no larger than that of every graph in InClass.", DescribeRole.Definition),
            Node("diameter-bound", "Minimizers have diameter at most six", "diam_le_six_of_isWienerMinimizer", "Every global Wiener minimizer in InClass has diameter at most 6, because diameter at least 7 forces Wiener index at least 2787 while the witness has value 2783.", DescribeRole.Theorem),
            Node("existence", "Existence of a bounded-diameter minimizer", "exists_wiener_minimizer_diam_le_six", "The registered order-42 event holds. A global Wiener minimizer exists and one such minimizer has diameter at most 6.", DescribeRole.Theorem),
            Node("minimum-diameter", "Minimum feasible diameter", "minimumDiameter", "minimumDiameter is the least diameter attained by a graph in InClass.", DescribeRole.Definition),
            Node("diameter-five", "Diameter-four exclusion gives minimum diameter five", "minimumDiameter_eq_five", "If every graph in InClass has diameter different from 4, then the least feasible diameter is 5. The Lean theorem explicitly assumes this exclusion. Buset’s published upper bound of 38 vertices at maximum degree 3 and diameter at most 4 supplies the premise.", DescribeRole.Theorem),
            Node("finite-row", "Cubic order-42 row under the diameter-four exclusion", "question_7_1_order42", "Under the external diameter-four exclusion, there is a global Wiener minimizer with diameter at most minimumDiameter + 1. Buset’s degree–diameter bound supplies the exclusion and gives minimumDiameter = 5 together with the diameter-five witness and the radius-three bound. This result addresses the cubic order-42 instance of Question 7.1.", DescribeRole.Theorem, true, FiniteRow(),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("prizmic-2026-question-7-1-cubic-order-42"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role, bool citeSource = false, Formula? formula = null,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
        DescribeId.Create("prizmic-order42-" + id),
        DeclarationHandle.Create(Prefix + declaration), H(title),
        formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(formula),
        citeSource
            ? AssessedProvenance.FromRepo(Source)
            : AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role, openProblemResolutionClaim: resolution);

    private static Formula FiniteRow()
    {
        var graphType = Call("SimpleGraph", Call("Fin", D(4, 2)));
        var g = F.Id("G");
        var h = F.Id("H");
        var noDiameterFour = new Formula.Bind(FormulaQuantifier.ForAll,
            FormulaIdentifier.Create("G"), graphType,
            Logic(Call("InClass", g), FormulaLogicOperator.Implies,
                new Formula.Relation(Call("diam", g), FormulaRelationOperator.NotEqual, D(4))));
        var minimizer = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("H"), graphType,
            Logic(Call("IsWienerMinimizer", h), FormulaLogicOperator.And,
                new Formula.Relation(Call("diam", h), FormulaRelationOperator.LessThanOrEqual,
                    new Formula.Binary(F.Id("minimumDiameter"), FormulaBinaryOperator.Add, D(1)))));
        return Disp(Logic(noDiameterFour, FormulaLogicOperator.Implies, minimizer));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Logic(Formula left, FormulaLogicOperator connective, Formula right) =>
        new Formula.Logic(left, connective, right);
}
