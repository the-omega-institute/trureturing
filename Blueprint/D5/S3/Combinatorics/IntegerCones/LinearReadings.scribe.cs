using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerCones;

internal sealed class LinearReadingsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerCones/LinearReadings";

    public DocumentDefinition Create()
    {
        Formula vchosen = F.Id("chosen");
        Formula vhalf = F.Id("half");
        Formula vi = F.Id("i");
        Formula vk = F.Id("k");
        Formula vl = F.Id("l");
        Formula vm = F.Id("m");
        Formula vq = F.Id("q");
        Formula vr = F.Id("r");
        Formula vv = F.Id("v");
        Formula vw = F.Id("w");
        Formula vy = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Eight integer rows span the vectors with one parity condition, and five is the least number and 29 the least cost of tabulated rows that determine a solution.",
            H("Linear readings that determine an integer vector"),
            Blocks(
                Paragraph(Text("For an integer vector v = (a, b, c, d, e) let read(i, v) be its product with the row i of a fixed table of seventeen integer rows. The first eight rows are called cyclic. adm(v) says that the seven numbers a, e, a + d, b + c, b + c + d, b + d + e and c + d + e are nonnegative, and separates(l) that two such vectors with equal readings for the rows in the list l are equal.")),
                Paragraph(Text("five(v) consists of the readings a, e, a + d, b + c and b + d + e, inverse(y) is the vector with these five readings y, and cost(l) adds given natural costs of the rows in l. cyc(k) is the combination of the eight cyclic rows with the integer coefficients k, half is the vector (1, 1, 1, 0, 1), and even(m) says that the integer m is even. The functions a, b, c and e give the coordinates of a vector.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("cyclic-rows-span-iff-even", "cyclic_rows_span_iff_even", "The span of the cyclic rows",
                    All(vv, Same(Some(vk, Eq(vv, C("cyc", vk))), C("even", Plus(Plus(Plus(C("a",
                        vv), C("b", vv)), C("c", vv)), C("e", vv))))),
                    "The coefficients k may be negative.",
                    "This is Omega.SevenInequalities.cyclic_span_iff."),
                Law("integer-cyclic-readings-iff", "integer_cyclic_readings_iff", "Vectors with divisible cyclic readings",
                    All(Vars(vq, vv), Same(All(vi, If(C("cyclic", vi), Some(vm, Eq(C("read", vi,
                        vv), Times(vq, vm))))), Or(Some(vw, Eq(vv, Times(vq, vw))), Some(vw,
                        Eq(Times(D(2), vv), Times(vq, Plus(Times(D(2), vw), vhalf))))))),
                    "For q different from zero this describes the rational vectors v/q with integer cyclic readings.",
                    "This is Omega.SevenInequalities.divides_cyclic_readings_iff."),
                Law("cyclic-arrays-iff", "cyclic_arrays_iff", "Which arrays are cyclic readings",
                    And(All(vy, Same(Some(vv, All(vi, If(C("cyclic", vi), Eq(C("read", vi, vv),
                        C("y", vi))))), And(C("even", Minus(C("y", D(2)), C("y", D(6)))), Eq(C("y",
                        D(1)), Plus(Plus(C("y", D(6)), Times(D(2), C("y", D(7)))), Times(D(2), C("y",
                        D(8))))), Eq(C("y", D(3)), Minus(C("y", D(1)), C("y", D(2)))), Eq(C("y", D(4)),
                        Minus(C("y", D(1)), Times(D(2), C("y", D(5)))))))), All(Vars(vv, vw),
                        If(All(vi, If(C("cyclic", vi), Eq(C("read", vi, vv), C("read", vi, vw)))),
                        Eq(vv, vw)))),
                    "The index i runs over the eight cyclic rows.",
                    "These are Omega.SevenInequalities.cyclic_readings_iff and cyclic_readings_injective."),
                Law("five-readings-integer-inverse", "five_readings_integer_inverse", "Five readings with an integer inverse",
                    All(vy, And(Eq(C("five", C("inverse", vy)), vy), All(vv, If(Eq(C("five", vv),
                        vy), Eq(vv, C("inverse", vy)))))),
                    "The inverse uses sums and differences of the readings only.",
                    "This is Omega.SevenInequalities.fiveReadings_bijective."),
                Law("fewer-than-five-readings-fail", "fewer_than_five_readings_fail", "Fewer than five readings are not enough",
                    And(All(vl, If(Lt(C("length", vl), D(5)), Some(Vars(vv, vw), And(C("adm", vv),
                        C("adm", vw), Ne(vv, vw), All(vr, If(C("member", vr, vl), Eq(C("dot", vr, vv),
                        C("dot", vr, vw)))))))), All(vl, If(C("separates", vl), Le(D(5), C("length",
                        vl))))),
                    "The rows in l are arbitrary integer vectors, and dot(r, v) is the product of r and v.",
                    "These are Omega.SevenInequalities.indistinguishable_of_length_lt_five and five_le_length_of_separates."),
                Law("least-total-cost-is-twenty-nine", "least_total_cost_is_twenty_nine", "The least total cost",
                    And(All(vl, If(C("separates", vl), Le(D(2, 9), C("cost", vl)))), C("separates",
                        vchosen), Eq(C("cost", vchosen), D(2, 9))),
                    "chosen is the list of the five rows with the readings a, e, a + d, b + c and b + d + e. A row that occurs twice in l is paid twice.",
                    "These are Omega.SevenInequalities.cost_ge_of_separates and fiveReadings_optimal."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
