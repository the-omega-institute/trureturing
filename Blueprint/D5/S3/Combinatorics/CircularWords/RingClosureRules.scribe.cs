using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CircularWords;

internal sealed class RingClosureRulesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/CircularWords/RingClosureRules.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two step rules on a ring of positions have, among nonempty sets, only the whole ring and the complements of residue "
        + "classes modulo three as solutions, and each of three further rules singles out the whole ring.",
        H("Step rules on a ring of positions"),
        Blocks(
            Theorem("ring-closure-rules", "ring_closure_tfae", "Rules that fill the ring", RulesFormula(),
                "The ring has n positions, numbered modulo n, with n at least 1, and Y is a nonempty set of positions. "
                + "The first hypothesis says that each member is followed by a member one or two places on. The second says that of two "
                + "members i and i+2, the position i+1 or the position i+3 is a member. The operator TFAE says that the listed statements are pairwise "
                + "equivalent. In particular, adding either the second or the third listed rule to the two hypotheses leaves the whole "
                + "ring as the only nonempty solution. The fourth listed rule is implied by each of these two rules. It only excludes a "
                + "hole that has two adjacent members on each side.",
                "Two adjacent members exist. From a member i the first hypothesis gives i+1, or else i+2, and then the second "
                + "gives i+1 or i+3. Suppose i and i+1 are members and i+2 is not. The first hypothesis at i+1 gives i+3, and the second at i+1 "
                + "gives i+4, so the hole at i+2 has two adjacent members on each side. The fourth rule excludes this, so adjacent pairs move forward "
                + "by one place, and by induction they reach every position. The second listed rule implies the fourth directly. The third "
                + "implies it when applied at i+1, because i+1 and i+4 are members. The whole ring satisfies every rule.",
                "The following examples are checked by hand and are not Lean declarations. On the integers the nonnegative numbers satisfy "
                + "both hypotheses and the last three listed rules, so a finite ring is needed. The empty set satisfies them too. For n = 5 a single "
                + "position violates only the first hypothesis. For n = 4 the two even positions violate only the second."),
            Theorem("ring-closure-classification", "ring_closure_classification", "The solutions of the two step rules",
                ClassificationFormula(),
                "Here the second rule is the stronger one: two members at distance two are followed directly by a third. The map "
                + "residue takes a position modulo n to its class modulo 3, which is defined because 3 divides n. If 3 does not divide n, the two "
                + "rules alone force the whole ring. If 3 divides n, there are exactly three other nonempty solutions, one for each residue class. "
                + "Such a solution violates each of the last three rules listed in Theorem 1.1.",
                "If Y contains three consecutive members i, i+1, i+2, the second rule at i gives i+3, so the triple moves forward and fills the ring. "
                + "Otherwise start from two adjacent members a and a+1, which exist as in Theorem 1.1. The position a+2 is not a member, so the first rule at "
                + "a+1 gives a+3 and the second gives a+4. Repeating this, the positions a+3k and a+3k+1 are members and a+3k+2 is not, for every natural k. "
                + "If 3 did not divide n, then 3k = 2 modulo n for some k, and a+2 would be a member. So 3 divides n and Y is the complement of the class "
                + "of a+2. Conversely, both rules hold for such a complement, by checking the three classes.",
                "The weaker second hypothesis of Theorem 1.1 would not suffice here. For n = 4 the positions 0, 1 and 2 satisfy it together with the "
                + "first rule. This example is checked by hand and is not a Lean declaration."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, Formula formula, params string[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text[0])), Paragraph(Text(text[1])), Paragraph(Text(text[2]))), DescribeRole.Theorem);

    private static Formula X(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(X(name))), [.. args]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Par(a), FormulaLogicOperator.Implies, Par(b));
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Or(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Or, b);
    private static Formula Mem(byte shift) => new Formula.Relation(
        shift == 0 ? X("i") : Seq(X("i"), Plus, D(shift)), FormulaRelationOperator.MemberOf, X("Y"));
    private static Formula Rule(Formula premise, Formula conclusion) => All("i", Ring, Imp(premise, conclusion));
    private static Formula Ring => Call("ZMod", X("n"));

    private static Formula Setting(Formula body) =>
        All("n", Nat, Imp(new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, X("n")),
            All("Y", Call("Set", Ring), body)));
    private static Formula Nonempty => new Formula.Relation(X("Y"), FormulaRelationOperator.NotEqual, Emptyset);
    private static Formula Whole => new Formula.Relation(X("Y"), FormulaRelationOperator.Equal, Ring);
    private static Formula Step => Par(Rule(Mem(0), Or(Mem(1), Mem(2))));

    private static Formula RulesFormula() => Setting(Imp(
        And(Nonempty, And(Step, Par(Rule(And(Mem(0), Mem(2)), Or(Mem(1), Mem(3)))))),
        Call("TFAE", Whole,
            Rule(And(Mem(0), Mem(1)), Mem(2)),
            Rule(And(Mem(0), Mem(3)), Mem(1)),
            Rule(And(Mem(0), And(Mem(1), And(Mem(3), Mem(4)))), Mem(2)))));

    private static Formula ClassificationFormula() => Setting(Imp(Nonempty, new Formula.Logic(
        Par(And(Step, Par(Rule(And(Mem(0), Mem(2)), Mem(3))))), FormulaLogicOperator.Iff,
        Par(Or(Whole, Par(And(new Formula.Relation(D(3), FormulaRelationOperator.Divides, X("n")),
            new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("c"), Call("ZMod", D(3)),
                new Formula.Relation(X("Y"), FormulaRelationOperator.Equal, Seq(OpenBrace, X("i"), Sp, InMacro, Sp, Ring, Sp, Mid, Sp,
                    new Formula.Relation(Call("residue", X("i")), FormulaRelationOperator.NotEqual, X("c")), CloseBrace))))))))));
}
