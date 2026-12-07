using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PowerGraphs;

internal sealed class CycleFourthCertificateDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/PowerGraphs/CycleFourthCertificate.";

    public DocumentDefinition Create()
    {
        var s = F.Id("s");
        var xs = F.Id("xs");
        var n = F.Id("n");
        var w = F.Id("w");
        var i = F.Id("i");
        var j = F.Id("j");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var booleans = Seq(Mathbb, Grp(F.Id("B")));
        var length = Add(n, D(1));
        var vertices = Call("Fin", length);
        var word = Seq(vertices, Sp, To, Sp, booleans);
        var p = Call("run", Call("start", s), xs);
        var walk = All(s, Call("Fin", D(1, 6)), All(xs, Call("List", booleans),
            Implies(Equal(Call("word", p), s),
            Implies(AtMost(D(1, 1), Call("len", p)),
            Implies(AtMost(D(5), Call("zeros", p)),
            Implies(AtMost(D(5), Call("ones", p)),
            Implies(AtMost(D(2), Call("rises", p)),
                new Formula.Not(AtMost(Call("cost", p), D(1, 0))))))))));
        Formula BitAt(Formula index) => Seq(w, Open, index, Close);
        Formula RiseAt(Formula offset) =>
            Seq(Open, BitAt(i), Sp, Land, Sp, Neg, Sp, BitAt(Sub(i, offset)), Close);
        Formula Indicator(Formula bit) => Call("toNat", bit);
        Formula OverVertices(Formula value) =>
            Seq(Sum, Underscore, Grp(i, InMacro, Sp, vertices), Sp, value);
        var charge = All(n, naturals, All(w, word, All(i, vertices,
            Equal(Call("cyclicCharge", w, i),
                Seq(Sum, Underscore, Grp(j, Eq, D(1)), Caret, Grp(D(4)), Sp, Indicator(RiseAt(j)))))));
        var cyclic = All(n, naturals, All(w, word,
            Implies(AtMost(D(1, 1), length),
            Implies(AtMost(D(5), OverVertices(Indicator(Seq(Neg, Sp, BitAt(i))))),
            Implies(AtMost(D(5), OverVertices(Indicator(BitAt(i)))),
            Implies(AtMost(D(2), OverVertices(Indicator(RiseAt(D(1))))),
                new Formula.Not(AtMost(OverVertices(Call("cyclicCharge", w, i)), D(1, 0)))))))));
        return DocumentDefinition.Create(ScribeNode.Create(
            "A finite lower bound for the fourth-power deficit of cyclic binary words.",
            H("The fourth-power cyclic deficit"),
            Blocks(
                Node("cycle-fourth-closed-walk-budget", "closedWalk_not_cost_le_ten",
                    "Budget exclusion for closed walks", walk, DescribeRole.Theorem,
                    "The register stores four preceding bits. An appended one pays one unit for every zero in the register. "
                    + "The search caps the length, zero, one and rise counters at eleven, five, five and two. "
                    + "A verified return-cost potential prunes branches above budget ten. The rank decreases whenever "
                    + "the capped state changes within budget, so the finite search covers walks of arbitrary length. "
                    + "The private theorem certificate checks all sixteen seeds with fuel forty-eight. The fourth-power "
                    + "classification uses this checked instance through the cyclic-word budget exclusion."),
                Node("cycle-fourth-local-charge", "cyclicCharge",
                    "Charge at a cyclic position", charge, DescribeRole.Definition,
                    "The formula displays the positive-length specialization used by the theorem. "
                    + "A position colored one pays one unit for each of the preceding four positions colored zero. "
                    + "A position colored zero pays zero."),
                Node("cycle-fourth-cyclic-budget", "cyclic_not_charge_le_ten",
                    "Budget exclusion for cyclic words", cyclic, DescribeRole.Theorem,
                    "Seeding the register with the four bits preceding index zero makes a full period into a closed walk. "
                    + "The counters record the length, the two color counts, the number of zero-to-one transitions "
                    + "and the sum of the cyclic charges."))));
    }

    private static DocumentBlock Node(string id, string name, string title, Formula statement,
        DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, Open, body, Close);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Implies(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
}
