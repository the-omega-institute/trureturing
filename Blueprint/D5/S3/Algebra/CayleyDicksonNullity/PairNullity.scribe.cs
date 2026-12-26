using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CayleyDicksonNullity;

internal sealed class PairNullityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Algebra/CayleyDicksonNullity/PairNullity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An integer attached to two binary indices, with its closed form, support, distribution and total.",
        H("The nullity integer of two binary indices"),
        Blocks(
            Paragraph(
                Text("For two indices "),
                M(F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                Text(" the integer "),
                M(Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" defined here is the dimension of the space annihilated by the element "),
                M(F.Id("e"), Underscore, Grp(F.Id("a")), Sp, Plus, Sp, F.Id("e"), Underscore, Grp(F.Id("b"))),
                Text(" of the standard Cayley–Dickson algebra with "),
                M(D(2), Caret, Grp(F.Id("n"))),
                Text(" basis vectors. That fact is proved for all characteristics other than two in a "
                    + "separate document. The present results concern the integer itself and use only "
                    + "elementary counting.")),
            Paragraph(
                Text("Indices are natural numbers written in binary. The digit of "),
                M(F.Id("a")),
                Text(" at the position of value "),
                M(D(2), Caret, Grp(F.Id("t"))),
                Text(" is "),
                M(Op("bit"), Underscore, Grp(F.Id("t")), Open, F.Id("a"), Close),
                Text(", and "),
                M(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                Text(" is the number whose digits are the sums modulo two of the digits of "),
                M(F.Id("a")),
                Text(" and "),
                M(F.Id("b")),
                Text(".")),
            Definition("Indep", "Independent indices", IndepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Two digit vectors over the field with two elements are linearly independent "
                        + "exactly when both are nonzero and they differ."))),
            Definition("nu", "The nullity integer", NuFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The indices "),
                    M(F.Id("a"), Comma, Sp, F.Id("b")),
                    Text(" range over all natural numbers. For "),
                    M(F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"), Plus, D(1))),
                    Text(" the first line is the case of two indices in the same half. Subtraction is "
                        + "subtraction of natural numbers, which gives zero whenever the difference would be "
                        + "negative. The next theorem shows that this never happens."))),
            Definition("digitXor", "Parity of a range of digits", DigitXorFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the parity of the number of digits equal to one in the positions from "),
                    M(F.Id("l")),
                    Text(" to "),
                    M(F.Id("u"), Sp, Minus, Sp, D(1)),
                    Text("."))),
            Definition("initialRun", "Length of the initial run", InitialRunFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Write "),
                    M(F.Id("x")),
                    Text(" with exactly "),
                    M(F.Id("w")),
                    Text(" binary digits, with leading zeros if necessary. The number "),
                    M(Rho, Underscore, Grp(F.Id("w")), Open, F.Id("x"), Close),
                    Text(" is the length of the longest initial segment that consists of equal digits. For "),
                    M(F.Id("w"), Sp, Eq, Sp, D(0)),
                    Text(" it is zero."))),
            Theorem("nu_recursion", "The recursion holds in the integers", NuRecursionFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("In the second clause the difference is formed in the integers. The content is the "
                        + "bound "),
                    M(
                        D(2), Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp,
                        Leq, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4)),
                    Text(" for independent "),
                    M(F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"))),
                    Text(". It follows by induction from the two cases of the definition."))),
            Theorem("nu_symm", "Symmetry", NuSymmFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The definition treats the two indices alike, and independence is a symmetric "
                        + "relation. The statement follows by induction on "),
                    M(F.Id("n")),
                    Text("."))),
            Theorem("nu_opposite", "Indices in opposite halves", NuOppositeFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The first index lies in the lower half and the second one in the upper half, so "),
                    M(F.Id("i")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(" are the residues modulo "),
                    M(D(2), Caret, Grp(F.Id("n"))),
                    Text(". The equation is written without subtraction. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" and "),
                    M(F.Id("i"), Sp, Eq, Sp, D(1)),
                    Text(", "),
                    M(F.Id("j"), Sp, Eq, Sp, D(2)),
                    Text(" it reads "),
                    M(D(4), Sp, Plus, Sp, D(4), Sp, Plus, Sp, D(0), Sp, Eq, Sp, D(8)),
                    Text("."))),
            Theorem("card_indep", "The number of independent pairs", CardIndepFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The independent pairs are the ordered pairs of distinct elements among the "),
                    M(D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1)),
                    Text(" nonzero indices. The other pairs have a zero entry or two equal entries. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" the two numbers are "),
                    M(D(4, 2)),
                    Text(" and "),
                    M(D(2, 2)),
                    Text("."))),
            Theorem("nu_closed_form", "Closed form", NuClosedFormFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The first clause holds for all natural numbers "),
                    M(F.Id("a"), Comma, Sp, F.Id("b")),
                    Text(". In the second clause the bounds on "),
                    M(F.Id("a")),
                    Text(" and "),
                    M(F.Id("b")),
                    Text(" cannot be dropped. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(4)),
                    Text(", "),
                    M(F.Id("a"), Sp, Eq, Sp, D(1, 7)),
                    Text(" and "),
                    M(F.Id("b"), Sp, Eq, Sp, D(2)),
                    Text(" the value is "),
                    M(D(4)),
                    Text(", because "),
                    M(D(1, 7)),
                    Text(" is not below "),
                    M(D(8)),
                    Text(" and has the residue "),
                    M(D(1)),
                    Text(" modulo "),
                    M(D(8)),
                    Text(", while the sum is "),
                    M(D(0)),
                    Text(".")),
                Paragraph(
                    Text("The number "),
                    M(F.Id("r")),
                    Text(" is the least number of low digits at which the two indices are already "
                        + "independent. A digit of "),
                    M(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" is one exactly where the digits of "),
                    M(F.Id("a")),
                    Text(" and "),
                    M(F.Id("b")),
                    Text(" differ, so it records whether the halving step at that position stays in one half "
                        + "or crosses to the other.")),
                Paragraph(
                    Text("The proof iterates the recursion. A step from level "),
                    M(F.Id("n")),
                    Text(" to level "),
                    M(F.Id("n"), Sp, Plus, Sp, D(1)),
                    Text(" in one half doubles the sum. A crossing step replaces a value "),
                    M(F.Id("v")),
                    Text(" by "),
                    M(D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4), Sp, Minus, Sp, D(2), Sp, F.Id("v")),
                    Text(". Here "),
                    M(D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4)),
                    Text(" is four times the sum of the powers "),
                    M(D(2), Caret, Grp(F.Id("n"), Minus, F.Id("s"))),
                    Text(" over "),
                    M(D(3), Sp, Leq, Sp, F.Id("s"), Sp, Leq, Sp, F.Id("n")),
                    Text(". Subtracting twice the formula for "),
                    M(F.Id("v")),
                    Text(" therefore complements every parity in the sum and adds a new last term with "
                        + "parity one, as the additional digit one of "),
                    M(Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" requires."))),
            Theorem("nu_ne_zero_iff", "Support", NuNeZeroIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The hypothesis says that "),
                    M(F.Id("t")),
                    Text(" is the highest position in which the two indices differ. Above it the value is "
                        + "only doubled. At position "),
                    M(F.Id("t")),
                    Text(" the two residues lie in opposite halves, and "),
                    M(D(2), Caret, Grp(F.Id("t")), Sp, Minus, Sp, D(4), Sp, Minus, Sp, D(2), Sp, F.Id("v")),
                    Text(" is positive for "),
                    M(F.Id("t"), Sp, Geq, Sp, D(3)),
                    Text(" by the bound on "),
                    M(F.Id("v")),
                    Text(". For "),
                    M(F.Id("t"), Sp, Eq, Sp, D(2)),
                    Text(" it equals zero."))),
            Theorem("nu_distribution", "Distribution of the values", NuDistributionFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The values are all multiples of four below "),
                    M(D(2), Caret, Grp(F.Id("n"), Minus, D(1))),
                    Text(". The number of ordered pairs with value "),
                    M(D(4), Sp, F.Id("x")),
                    Text(" depends on "),
                    M(F.Id("x")),
                    Text(" only through the length of its initial run of equal digits, apart from the "
                        + "additional term at "),
                    M(F.Id("x"), Sp, Eq, Sp, D(0)),
                    Text(". The last two clauses count unordered pairs with the smallest and with the "
                        + "largest value.")),
                Paragraph(
                    Text("Neither bound on "),
                    M(F.Id("n")),
                    Text(" can be lowered. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(2)),
                    Text(" all "),
                    M(D(6)),
                    Text(" unordered pairs have the value "),
                    M(D(0)),
                    Text(", while the third clause would give "),
                    M(D(9)),
                    Text(". For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" the smallest and the largest value are both "),
                    M(D(0)),
                    Text(", and all "),
                    M(D(2, 8)),
                    Text(" unordered pairs have it, while the last clause would give "),
                    M(D(1, 2)),
                    Text(".")),
                Paragraph(
                    Text("For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(4)),
                    Text(" the values are "),
                    M(D(0)),
                    Text(" and "),
                    M(D(4)),
                    Text(". There are "),
                    M(D(7, 8)),
                    Text(" unordered pairs with value "),
                    M(D(0)),
                    Text(" and "),
                    M(D(4, 2)),
                    Text(" with value "),
                    M(D(4)),
                    Text(", which together are the "),
                    M(D(1, 2, 0)),
                    Text(" pairs of distinct indices below "),
                    M(D(1, 6)),
                    Text(".")),
                Paragraph(
                    Text("The recursion counts the pairs at level "),
                    M(F.Id("n"), Sp, Plus, Sp, D(1)),
                    Text(" from those at level "),
                    M(F.Id("n")),
                    Text(". Pairs in one half have the value "),
                    M(D(4), Sp, Open, D(2), Sp, F.Id("y"), Close),
                    Text(", where "),
                    M(D(4), Sp, F.Id("y")),
                    Text(" is the value of the residues. Independent residues in opposite halves give the "
                        + "value "),
                    M(D(4), Sp, Open, D(2), Sp, F.Id("z"), Sp, Plus, Sp, D(1), Close),
                    Text(", where the residues have the value "),
                    M(
                        D(4), Sp, Open, D(2), Caret, Grp(F.Id("n"), Minus, D(3)), Sp, Minus, Sp, D(1), Sp, Minus, Sp,
                        F.Id("z"), Close),
                    Text(". All other pairs have value zero. Appending a digit to "),
                    M(F.Id("x")),
                    Text(" and complementing it change the length of the initial run in the way the formula "
                        + "describes."))),
            Theorem("sum_nu", "Total over all pairs", SumNuFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(0)),
                    Text(" and "),
                    M(F.Id("n"), Sp, Eq, Sp, D(1)),
                    Text(" the factor "),
                    M(D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4)),
                    Text(" is read as zero, and both sides vanish. For "),
                    M(F.Id("n"), Sp, Eq, Sp, D(3)),
                    Text(" the total is "),
                    M(D(1, 6, 8)),
                    Text(", which is "),
                    M(D(4, 2)),
                    Text(" times "),
                    M(D(4)),
                    Text(". The recursion gives a linear recursion for the total. The pairs in opposite "
                        + "halves contribute "),
                    M(
                        Open, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1), Close, Open, D(2), Caret,
                        Grp(F.Id("n")), Sp, Minus, Sp, D(2), Close),
                    Text(" times "),
                    M(D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4)),
                    Text(" minus a multiple of the previous total, and the pairs in one half contribute the "
                        + "same multiple with the opposite sign."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) => "cd-pair-nullity-" + name.Replace('_', '-').ToLowerInvariant();

    private static Formula IndepFormula() => Seq(
            Forall, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp,
            Op("I"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Iff, Sp, Open, F.Id("a"), Sp, Neq, Sp, D(0),
            Sp, Land, Sp, F.Id("b"), Sp, Neq, Sp, D(0), Sp, Land, Sp, F.Id("a"), Sp, Neq, Sp, F.Id("b"), Close);

    private static Formula NuFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, Nu, Underscore, Grp(D(0)), Open, F.Id("a"), Comma, Sp, F.Id("b"),
            Close, Sp, Eq, Sp, D(0), Sp, Land, Sp, Nu, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, F.Id("a"), Comma,
            Sp, F.Id("b"), Close, Sp, Eq, Sp, Begin, Grp(F.Id("cases")), Sp, D(2), Sp, Nu, Underscore, Grp(F.Id("n")),
            Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Amp, Sp, Open, F.Id("a"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("n")), Sp, Iff, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Close, Sp, RowBreak, Sp,
            D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4), Sp, Minus, Sp, D(2), Sp, Nu, Underscore, Grp(F.Id("n")),
            Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Amp, Sp, Neg, Sp, Open, F.Id("a"), Sp, Lt, Sp, D(2),
            Caret, Grp(F.Id("n")), Sp, Iff, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Close, Sp, Land,
            Sp, Op("I"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, RowBreak, Sp, D(0), Sp, Amp, Sp,
            Op("else"), Sp, End, Grp(F.Id("cases")), Sp, Quad, Sp, Open, F.Id("i"), Sp, Eq, Sp, F.Id("a"), Sp,
            Op("mod"), Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, F.Id("j"), Sp, Eq, Sp, F.Id("b"), Sp, Op("mod"),
            Sp, D(2), Caret, Grp(F.Id("n")), Close);

    private static Formula DigitXorFormula() => Seq(
            Forall, Sp, F.Id("k"), Comma, Sp, F.Id("l"), Comma, Sp, F.Id("u"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, Op("X"), Open, F.Id("k"), Comma, Sp, F.Id("l"), Comma, Sp, F.Id("u"),
            Close, Sp, Eq, Sp, Open, Sp, Sum, Underscore, Grp(F.Id("l"), Sp, Leq, Sp, F.Id("t"), Sp, Lt, Sp,
            F.Id("u")), Sp, Op("bit"), Underscore, Grp(F.Id("t")), Open, F.Id("k"), Close, Sp, Close, Sp, Op("mod"),
            Sp, D(2));

    private static Formula InitialRunFormula() => Seq(
            Forall, Sp, F.Id("w"), Comma, Sp, F.Id("x"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp,
            Rho, Underscore, Grp(F.Id("w")), Open, F.Id("x"), Close, Sp, Eq, Sp, Max, Sp, OpenBrace, Sp, F.Id("r"),
            Sp, Leq, Sp, F.Id("w"), Sp, Mid, Sp, Forall, Sp, F.Id("t"), Comma, Sp, Quad, Sp, F.Id("w"), Sp, Minus, Sp,
            F.Id("r"), Sp, Leq, Sp, F.Id("t"), Sp, Lt, Sp, F.Id("w"), Sp, Implies, Sp, Op("bit"), Underscore,
            Grp(F.Id("t")), Open, F.Id("x"), Close, Sp, Eq, Sp, Op("bit"), Underscore, Grp(F.Id("w"), Minus, D(1)),
            Open, F.Id("x"), Close, Sp, CloseBrace);

    private static Formula NuRecursionFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, Open, Open, F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp,
            Iff, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Close, Sp, Implies, Sp, Nu, Underscore,
            Grp(F.Id("n"), Plus, D(1)), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, D(2), Sp, Nu,
            Underscore, Grp(F.Id("n")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Close, Sp, Land, Sp, Open, Neg,
            Sp, Open, F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Iff, Sp, F.Id("b"), Sp, Lt, Sp, D(2),
            Caret, Grp(F.Id("n")), Close, Sp, Land, Sp, Op("I"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp,
            Implies, Sp, Nu, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp,
            Eq, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4), Sp, Minus, Sp, D(2), Sp, Nu, Underscore,
            Grp(F.Id("n")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Op("in"), Sp, Mathbb, Grp(F.Id("Z")),
            Close, Sp, Land, Sp, Open, Neg, Sp, Open, F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Iff, Sp,
            F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Close, Sp, Land, Sp, Neg, Sp, Op("I"), Open,
            F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Implies, Sp, Nu, Underscore, Grp(F.Id("n"), Plus, D(1)), Open,
            F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, D(0), Close, Sp, Quad, Sp, Open, F.Id("i"), Sp, Eq,
            Sp, F.Id("a"), Sp, Op("mod"), Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, F.Id("j"), Sp, Eq, Sp,
            F.Id("b"), Sp, Op("mod"), Sp, D(2), Caret, Grp(F.Id("n")), Close);

    private static Formula NuSymmFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Eq, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("b"), Comma, Sp, F.Id("a"), Close);

    private static Formula NuOppositeFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Forall, Sp,
            F.Id("i"), Comma, Sp, F.Id("j"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Quad, Sp, Open,
            Op("I"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Implies, Sp, Nu, Underscore, Grp(F.Id("n"),
            Plus, D(1)), Open, F.Id("i"), Comma, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("j"), Close, Sp,
            Plus, Sp, D(4), Sp, Plus, Sp, D(2), Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("i"), Comma, Sp,
            F.Id("j"), Close, Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n")), Close, Sp, Land, Sp, Open, Neg, Sp, Op("I"),
            Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Implies, Sp, Nu, Underscore, Grp(F.Id("n"), Plus, D(1)),
            Open, F.Id("i"), Comma, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("j"), Close, Sp, Eq, Sp, D(0),
            Close);

    private static Formula CardIndepFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Lvert, Sp, OpenBrace,
            Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Mid, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt,
            Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Op("I"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp,
            CloseBrace, Sp, Rvert, Sp, Eq, Sp, Open, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1), Close, Open,
            D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(2), Close, Sp, Land, Sp, Lvert, Sp, OpenBrace, Sp, Open,
            F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Mid, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2),
            Caret, Grp(F.Id("n")), Comma, Sp, Neg, Sp, Op("I"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp,
            CloseBrace, Sp, Rvert, Sp, Eq, Sp, D(3), Sp, Cdot, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(2));

    private static Formula NuClosedFormFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("N")), Comma, Sp, Quad, Sp, Open, Neg, Sp, Op("I"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close,
            Sp, Implies, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp,
            D(0), Close, Sp, Land, Sp, Open, F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Land, Sp,
            F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Land, Sp, Op("I"), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Implies, Sp, Exists, Sp, F.Id("r"), Sp, Leq, Sp, F.Id("n"), Comma, Sp, Quad, Sp,
            F.Id("r"), Sp, Eq, Sp, Min, Sp, OpenBrace, Sp, F.Id("k"), Sp, Mid, Sp, Op("I"), Open, F.Id("a"), Sp,
            Op("mod"), Sp, D(2), Caret, Grp(F.Id("k")), Comma, Sp, F.Id("b"), Sp, Op("mod"), Sp, D(2), Caret,
            Grp(F.Id("k")), Close, Sp, CloseBrace, Sp, Land, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"),
            Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, D(4), Sp, Sum, Underscore, Grp(D(3), Sp, Leq, Sp, F.Id("s"), Sp,
            Lt, Sp, F.Id("n")), Sp, D(2), Caret, Grp(F.Id("n"), Minus, D(1), Minus, F.Id("s")), Sp, Op("X"), Open,
            Op("xor"), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Comma, Sp, Max, Open, F.Id("s"), Comma, Sp,
            F.Id("r"), Close, Comma, Sp, F.Id("n"), Close, Close);

    private static Formula NuNeZeroIffFormula() => Seq(
            Forall, Sp, F.Id("n"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, F.Id("a"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Land,
            Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Land, Sp, Op("bit"), Underscore,
            Grp(F.Id("t")), Open, F.Id("a"), Close, Sp, Neq, Sp, Op("bit"), Underscore, Grp(F.Id("t")), Open,
            F.Id("b"), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("s"), Sp, Gt, Sp, F.Id("t"), Comma, Sp, Quad, Sp,
            Op("bit"), Underscore, Grp(F.Id("s")), Open, F.Id("a"), Close, Sp, Eq, Sp, Op("bit"), Underscore,
            Grp(F.Id("s")), Open, F.Id("b"), Close, Close, Sp, Implies, Sp, Open, Nu, Underscore, Grp(F.Id("n")),
            Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Neq, Sp, D(0), Sp, Iff, Sp, D(3), Sp, Leq, Sp,
            F.Id("t"), Sp, Land, Sp, Op("I"), Open, F.Id("a"), Sp, Op("mod"), Sp, D(2), Caret, Grp(F.Id("t")), Comma,
            Sp, F.Id("b"), Sp, Op("mod"), Sp, D(2), Caret, Grp(F.Id("t")), Close, Close);

    private static Formula NuDistributionFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, Geq, Sp, D(3), Comma, Sp, Quad, Sp, OpenBrace, Sp, Nu, Underscore,
            Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Mid, Sp, F.Id("a"), Comma, Sp,
            F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, F.Id("a"), Sp, Neq, Sp, F.Id("b"), Sp,
            CloseBrace, Sp, Eq, Sp, OpenBrace, Sp, D(4), Sp, F.Id("x"), Sp, Mid, Sp, F.Id("x"), Sp, Lt, Sp, D(2),
            Caret, Grp(F.Id("n"), Minus, D(3)), Sp, CloseBrace, Sp, Land, Sp, Open, Forall, Sp, F.Id("x"), Sp, Lt, Sp,
            D(2), Caret, Grp(F.Id("n"), Minus, D(3)), Comma, Sp, Quad, Sp, Lvert, Sp, OpenBrace, Sp, Open, F.Id("a"),
            Comma, Sp, F.Id("b"), Close, Sp, Mid, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret,
            Grp(F.Id("n")), Comma, Sp, F.Id("a"), Sp, Neq, Sp, F.Id("b"), Comma, Sp, Nu, Underscore, Grp(F.Id("n")),
            Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, D(4), Sp, F.Id("x"), Sp, CloseBrace, Sp, Rvert,
            Sp, Eq, Sp, D(3), Sp, Cdot, Sp, D(2), Caret, Grp(F.Id("n"), Minus, D(1)), Sp, Open, D(2), Sp, Rho,
            Underscore, Grp(F.Id("n"), Minus, D(3)), Open, F.Id("x"), Close, Sp, Plus, Sp, D(1), Close, Sp, Plus, Sp,
            D(3), Sp, Cdot, Sp, D(2), Caret, Grp(F.Id("n"), Minus, D(1), Minus, Rho, Underscore, Grp(F.Id("n"), Minus,
            D(3)), Open, F.Id("x"), Close), Sp, Plus, Sp, DeltaLower, Open, F.Id("x"), Close, Close, Sp, Land, Sp,
            Lvert, Sp, OpenBrace, Sp, Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Mid, Sp, F.Id("a"), Sp, Lt,
            Sp, F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n")), Comma, Sp, Nu, Underscore, Grp(F.Id("n")), Open,
            F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Eq, Sp, D(0), Sp, CloseBrace, Sp, Rvert, Sp, Eq, Sp, D(2),
            Caret, Grp(F.Id("n"), Minus, D(2)), Sp, Open, D(6), Sp, F.Id("n"), Sp, Minus, Sp, D(5), Close, Sp, Plus,
            Sp, D(2), Sp, Land, Sp, Open, D(4), Sp, Leq, Sp, F.Id("n"), Sp, Implies, Sp, Lvert, Sp, OpenBrace, Sp,
            Open, F.Id("a"), Comma, Sp, F.Id("b"), Close, Sp, Mid, Sp, F.Id("a"), Sp, Lt, Sp, F.Id("b"), Sp, Lt, Sp,
            D(2), Caret, Grp(F.Id("n")), Comma, Sp, Nu, Underscore, Grp(F.Id("n")), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n"), Minus, D(1)), Sp, Minus, Sp, D(4), Sp,
            CloseBrace, Sp, Rvert, Sp, Eq, Sp, D(2), Caret, Grp(F.Id("n"), Minus, D(2)), Sp, Open, D(6), Sp,
            F.Id("n"), Sp, Minus, Sp, D(1, 5), Close, Sp, Plus, Sp, D(6), Close, Sp, Quad, Sp, Open, DeltaLower, Open,
            D(0), Close, Sp, Eq, Sp, D(5), Sp, Cdot, Sp, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(8), Comma, Sp,
            Quad, Sp, DeltaLower, Open, F.Id("x"), Close, Sp, Eq, Sp, D(0), Sp, Op("for"), Sp, F.Id("x"), Sp, Neq, Sp,
            D(0), Close);

    private static Formula SumNuFormula() => Seq(
            Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp, Quad, Sp, Sum, Underscore,
            Grp(F.Id("b"), Sp, Lt, Sp, D(2), Caret, Grp(F.Id("n"), Plus, D(1))), Sp, Sum, Underscore, Grp(F.Id("a"),
            Sp, Lt, Sp, F.Id("b")), Sp, Nu, Underscore, Grp(F.Id("n"), Plus, D(1)), Open, F.Id("a"), Comma, Sp,
            F.Id("b"), Close, Sp, Eq, Sp, Open, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(1), Close, Open, D(2),
            Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(2), Close, Open, D(2), Caret, Grp(F.Id("n")), Sp, Minus, Sp, D(4),
            Close);
}
