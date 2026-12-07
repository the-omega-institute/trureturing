using static StrataLint.Scribe.DefinitionDsl;
using L = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class PaintThresholdDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Algebra/sikora2026alon");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/Graph/Coloring/PaintThreshold",
            "Sikora's Question 9.5 has a linear paint threshold.",
            "evidence-not-specified-by-formal-manifest"),
        H("The least paint threshold grows linearly"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("paint-sikora-question-nine-five"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Coloring/PaintThreshold.sikora_question_9_5"),
                H("The least successful clique size"),
                StatementSource.FromAuthor(L.Disp(Threshold())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Paint(m, j) is the least uniform winning token budget of the complete multipartite graph with two size-m parts and j singleton parts. This graph is the join of the balanced complete bipartite graph and a j-clique. The subtraction m − 2 is in the natural numbers.")),
                    Paragraph(Text("The clique of size 42m succeeds. Select the least successful size. Every size k with k + 3 at most m fails, so this least size is at least m − 2. For m at least four, the lower bound is at least m/2, giving linear order.")),
                    Paragraph(Text("At k = 0 the clique is empty. For m = 1 the graph is complete, giving threshold zero. For m = 2 the graph at k = 0 is a four-cycle and the source's quadratic bound is zero. These are small-case deductions. The threshold theorem takes m positive."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sikora-2026-paint-threshold"),
                    ResolutionKind.Proved)))));

    private static Formula Threshold()
    {
        var m = Id("m");
        var k = Id("k");
        var j = Id("j");
        var nat = L.Seq(L.Mathbb, L.Grp(L.Id("N")));
        var least = Bind(FormulaQuantifier.ForAll, "j", nat,
            Implies(Equal(Call("Paint", m, j), Add(j, Num(2))), Le(k, j)));
        var bounds = And(Le(Subtract(m, Num(2)), k), Le(k, Multiply(Num(42), m)));
        return Bind(FormulaQuantifier.ForAll, "m", nat,
            Implies(new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, m),
                Bind(FormulaQuantifier.Exists, "k", nat,
                    And(And(Equal(Call("Paint", m, k), Add(k, Num(2))), least), bounds))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
