using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Coding;

internal sealed class ResidueWordRedundancyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/Coding/ResidueWordRedundancy";

    public DocumentDefinition Create()
    {
        Formula s = F.Id("s"), sel = F.Id("A"), r = F.Id("r"), n = F.Id("N"), i = F.Id("i"), j = F.Id("j"), l = F.Id("l"), m = F.Id("m"), t = F.Id("t");
        Formula x = F.Id("x"), y = F.Id("y"), u = F.Id("u"), v = F.Id("v"), zero = D(0), one = D(1);
        Formula prod = C("prod", s), chosen = C("select", sel, s), part = C("prod", chosen), coprime = C("pairwiseCoprime", s);
        return DocumentDefinition.Create(ScribeNode.Create(
            "The remainders of a number for pairwise coprime moduli have no redundancy when all numbers below the product are in use: blind selections, distance, undetected errors and unseen overflow.",
            H("Words of remainders without redundancy"),
            Blocks(
                Paragraph(Text("The moduli are the entries of a finite list s of natural numbers with product prod(s). The product of the empty list is 1. The word of a number is the list of its remainders. All letters except s, A and r stand for natural numbers, and rem(x, m) is the remainder of x divided by m.")),
                Paragraph(Text("A selection A is a Boolean function on the positions of the list, select(A, s) is the list of the entries at the positions where A is true, and len(s) is the number of entries. The distance dist(s, x, y) is the number of positions at which the words of x and y differ, separates(s, N) says that different numbers below N have different words, and same(s, x, y) that the words of x and y are equal.")),
                Paragraph(Text("A family r of numbers is a word, written word(s, r), when its value at every position is below the modulus there. It passes the check for N, written passes(s, N, r), when it is the word of a number below N. The statement at(s, i, m) says that m is the entry of s at position i.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("blind-selections-distance", "blind_selections_and_distance", "Leaving out one modulus, and distance one",
                    All(s, If(And(coprime, Lt(one, prod)), And(
                        Some(sel, And(Lt(part, prod), Eq(Plus(C("len", chosen), one), C("len", s)))),
                        All(sel, If(Lt(part, prod), Lt(C("len", chosen), C("len", s)))),
                        All(Vars(x, y), If(And(Lt(x, y), Lt(y, prod)), Le(one, C("dist", s, x, y)))),
                        C("separates", s, prod),
                        Some(Vars(x, y), And(Lt(x, y), Lt(y, prod), Eq(C("dist", s, x, y), one)))))),
                    "The first two clauses say that the largest number of moduli whose product is below prod(s) is one less than the number of all moduli. The last three clauses say that the smallest distance between the words of two different numbers below the product is 1.",
                    "The product is greater than 1 when there is at least one modulus and every modulus is greater than 1. If the product is 1, there is only the number 0 below it, and the last clause fails.",
                    "This is Omega.Arithmetic.NatList.full_crt_blind_count_distance_and_detection_limit."),
                Law("selection-blind-iff", "selection_is_blind_iff", "When the selected moduli no longer suffice",
                    All(Vars(s, sel), If(coprime, Same(No(C("separates", chosen, prod)), Lt(part, prod)))),
                    "This gives the product condition of the preceding theorem its meaning. A modulus equal to 1 can be left out without loss. If a modulus is 0, no number lies below the product, and both sides are false.",
                    "This is Omega.Arithmetic.NatList.not_separates_select_iff, with the case of the product 0 added."),
                Law("every-word-passes-iff", "every_word_passes_iff", "When the check rejects nothing",
                    All(Vars(s, n), If(coprime,
                        Same(All(r, If(C("word", s, r), C("passes", s, n, r))), Le(prod, n)))),
                    "If all numbers below the product are in use, every word is correct and the check detects no error. If only the numbers below a smaller N are in use, the check rejects some word. If a modulus is 0, there are no words, and both sides are true.",
                    "This is Omega.Arithmetic.NatList.every_word_passes_iff, with the case of the product 0 added."),
                Law("single-change-word", "single_change_is_a_word", "One changed remainder gives the word of another number",
                    All(Vars(s, x, i, m, t), If(And(coprime, C("at", s, i, m), Lt(t, m), Ne(t, C("rem", x, m))),
                        Some(y, And(Lt(y, prod), Eq(C("rem", y, m), t),
                            All(Vars(j, l), If(And(C("at", s, j, l), Ne(j, i)), Eq(C("rem", x, l), C("rem", y, l)))),
                            Eq(C("dist", s, x, y), one))))),
                    "The number x need not be below the product. The word of y agrees with the word of x at all positions except i. If a modulus is 0, every other modulus is 1, because it is coprime to 0, and no remainder can be changed.",
                    "This is Omega.Arithmetic.NatList.single_error_undetected, with the case of the product 0 added."),
                Law("overflow-readable-iff", "overflow_is_readable_iff", "Which remainders show that a sum leaves the range",
                    All(Vars(s, sel), If(coprime, Same(
                        All(Vars(x, u, y, v), If(And(Lt(x, prod), Lt(u, prod), Lt(y, prod), Lt(v, prod), C("same", chosen, x, u), C("same", chosen, y, v)),
                            Same(Le(prod, Plus(x, y)), Le(prod, Plus(u, v))))),
                        Le(prod, part)))),
                    "The left side says that the selected remainders of the two summands determine whether their sum reaches the product. Since the product of selected entries is at most prod(s), the right side says for a positive product that the two products are equal. If a modulus is 0, both sides are true.",
                    "This is Omega.Arithmetic.NatList.overflow_readable_select_iff, with the case of the product 0 added."),
                Law("partial-reading-overflow", "partial_reading_misses_overflow", "Two pairs of summands that a partial reading confuses",
                    All(Vars(s, sel), If(Lt(part, prod), And(C("same", chosen, zero, part),
                        Lt(Plus(zero, Paren(Less(prod, part))), prod), Eq(Plus(part, Paren(Less(prod, part))), prod)))),
                    "The moduli need not be pairwise coprime. The numbers 0 and prod(select(A, s)) have the same selected remainders, the second summand is the same in both sums, and only the second sum reaches the product.",
                    "This is Omega.Arithmetic.NatList.partial_channels_miss_overflow."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula No(Formula body) => new Formula.Not(body);
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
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
