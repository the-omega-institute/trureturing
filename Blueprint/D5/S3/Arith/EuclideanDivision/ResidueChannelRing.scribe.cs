using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.EuclideanDivision;

internal sealed class ResidueChannelRingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/EuclideanDivision/ResidueChannelRing";

    public DocumentDefinition Create()
    {
        Formula s = F.Id("s"), a = F.Id("a"), e = F.Id("e"), x = F.Id("x"), y = F.Id("y"), i = F.Id("i"), j = F.Id("j");
        Formula zero = D(0), one = D(1), prod = C("prod", s), len = C("len", s), coprime = C("pairwiseCoprime", s);
        return DocumentDefinition.Create(ScribeNode.Create(
            "For pairwise coprime moduli the integers modulo the product are the product of the residue rings; the integers that are one for a single modulus invert the map and are orthogonal idempotents.",
            H("The integers modulo a product of pairwise coprime moduli"),
            Blocks(
                Paragraph(Text("The moduli are the entries of a finite list s of natural numbers with product prod(s). The product of the empty list is 1. The ring residue(m) has the integers as elements and congruence modulo m as equality. The ring channels(s) has families of integers as elements. Its operations act at every position, and two families are equal in it, written equal(s, a, b), when a(i) and b(i) are congruent modulo the entry of s at i, for every position i of the list.")),
                Paragraph(Text("The letters x and y stand for integers, a and e for families of integers, and i and j for positions, counted from 0 and below the number len(s) of entries. The map res sends an integer x to the family with the value x at every position, which reads the residue of x for every modulus. The statement congruent(m, x, y) says that m divides the difference of x and y, and solves(s, a, x) that x is congruent to a(i) modulo the entry at i, for every position i.")),
                Paragraph(Text("The family e consists of switches, written switches(s, e), when e(i) is congruent to 1 modulo the entry at i and to 0 modulo the entry at every other position, for every position i.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("channel-ring-isomorphism", "channel_ring_isomorphism", "The map to the residues is a ring isomorphism",
                    All(s, If(coprime, And(
                        All(Vars(x, y), Same(C("congruent", prod, x, y), C("equal", s, C("res", x), C("res", y)))),
                        All(a, Some(x, C("equal", s, C("res", x), a))),
                        C("equal", s, C("res", zero), zero), C("equal", s, C("res", one), one),
                        All(Vars(x, y), And(C("equal", s, C("res", Plus(x, y)), Plus(C("res", x), C("res", y))),
                            C("equal", s, C("res", Times(x, y)), Times(C("res", x), C("res", y))),
                            C("equal", s, C("res", Neg(x)), Neg(C("res", x)))))))),
                    "The first clause says that the map is well defined and injective modulo the product, the second that it is surjective, and the rest that it preserves the ring structure. On the right, 0, 1 and the operations are those of channels(s). The Lean statement treats 0 and 1 in one clause about constants and the three operations in three separate clauses.",
                    "This is Omega.Arithmetic.NatList.crt_ring_isomorphism."),
                Law("switches-invert", "switches_invert_channels", "Switches give the inverse map",
                    All(s, If(coprime, And(Some(e, C("switches", s, e)),
                        All(e, If(C("switches", s, e), All(Vars(a, x), Same(C("solves", s, a, x), C("congruent", prod, x, C("sum", a, e, len))))))))),
                    "Here sum(a, e, n) is the sum of a(i) e(i) over the positions i below n. The first clause gives switches for any pairwise coprime moduli, and the second computes from them an integer with prescribed residues.",
                    "The clauses are Omega.Arithmetic.NatList.crtSolve_switches and solves_iff_weightedSum."),
                Law("switches-orthogonal", "switches_are_orthogonal_idempotents", "Switches are orthogonal idempotents with sum one",
                    All(Vars(s, e), If(And(coprime, C("switches", s, e)), And(
                        All(i, If(Lt(i, len), C("congruent", prod, Pow(C("e", i), D(2)), C("e", i)))),
                        All(Vars(i, j), If(And(Lt(i, len), Lt(j, len), Ne(i, j)), C("congruent", prod, Times(C("e", i), C("e", j)), zero))),
                        C("congruent", prod, C("sum", one, e, len), one)))),
                    "All congruences are modulo the product. The square in the first clause is written e(i) e(i) in the Lean statement, and in the last clause 1 is the family with the value 1 at every position.",
                    "This is Omega.Arithmetic.NatList.switches_idempotent_orthogonal."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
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
