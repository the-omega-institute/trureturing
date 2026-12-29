using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class OddWeightDigitsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/OddWeightDigits";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), c = F.Id("c"), f = F.Id("f"), x = F.Id("x"), y = F.Id("y"), z = F.Id("z");
        Formula S = F.Id("S"), m = F.Id("m");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Multiplying the binary digit weights by odd numbers and adding an offset changes neither which triples of words respect the digitwise heap operation nor how often a sample does.",
            H("Binary digits read with odd multiples of the powers of two"),
            Blocks(
                Paragraph(Text("A word consists of low digits u₀, u₁, … and a highest digit b. For a width m, integer multipliers a, an integer offset c and a Boolean function f of the low digits, the word is read as c + Σ 2^i (2aᵢ + 1) uᵢ + 2^m (b xor f(u)), where i runs through the numbers below m.")),
                Paragraph(Text("The statement agrees(m, a, c, f; x, y, z) says that 2^(m + 1) divides the difference between the sum of the readings of x and z and the sum of the readings of y and of the digitwise x xor y xor z. The number count(m, a, c, f; S) counts the entries (x, y, z) of the list S for which this holds.")),
                Paragraph(Text("The function f may depend on all low digits. A function of the first m digits is a function that ignores the others.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("odd-weight-digits-agreement", "agreement_iff", "The triples of agreement do not depend on the weights",
                    All(Vars(m, a, c, f, x, y, z), Same(C("agrees", m, a, c, f, x, y, z), C("agrees", m, D(0), D(0), f, x, y, z))),
                    "On the right all multipliers and the offset are zero, so the weights are the powers 2^i. The width m may be zero.",
                    "This is Omega.WeightedDigits.switch_agrees_iff."),
                Law("odd-weight-digits-score", "score_eq", "The number of agreements in a sample",
                    And(All(Vars(m, a, c, f, x, y, z), Same(Eq(C("test", m, a, c, f, x, y, z), F.Id("true")), C("agrees", m, a, c, f, x, y, z))), All(Vars(m, a, c, f, S), Eq(C("count", m, a, c, f, S), C("count", m, D(0), D(0), f, S)))),
                    "The first clause says that the Boolean test used for counting decides the agreement. The list S may be empty, and a triple that occurs several times is counted as often.",
                    "The clauses are Omega.WeightedDigits.switchTest_iff and switchScore_eq."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
