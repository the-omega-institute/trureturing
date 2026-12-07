using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Periodic;

internal sealed class PudelkoPhiTwoPDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Periodic/PudelkoPhiTwoP.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Recurrence/pudelko2025modular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact number of cyclic period classes of the alternating cyclotomic recurrence.",
        H("Periods of the alternating prime cyclotomic recurrence"),
        Blocks(
            Paragraph(Text("Write Nat for the natural numbers and AddCommGroupType for a type with "
                + "an additive commutative group instance. Nonzero p corresponds to the NeZero instance. "
                + "For a solution a, evaluation a(n) means evaluation of its underlying sequence. "
                + "The function card denotes Nat.card, and quotient uses the indicated setoid.")),
            Node("IsSolution", "The literal alternating recurrence",
                All([B("p", Nat()), B("A", Group()), B("a", Arrow(Nat(), A()))],
                    Equivalent(C("IsSolution", p(), a()), All([B("n", Nat())],
                        E(Seq(Sum, Underscore, Grp(F.Id("i"), Sp, InMacro, Sp, C("range", p())), Sp,
                            C("zsmul", new Formula.Power(Parenthesized(Seq(Minus, D(1))), F.Id("i")),
                                C("eval", a(), Add(n(), F.Id("i"))))), D(0))))),
                "Here zsmul denotes integer scalar multiplication. The summand is the integer scalar "
                + "((-1)^i) times a(n+i), for i from zero through p-1. The finite sum vanishes "
                + "at every n, giving the characteristic polynomial with alternating signs.", DescribeRole.Definition),
            Node("Solutions", "The set of solutions",
                All([B("p", Nat()), B("A", Group())],
                    E(C("Solutions", p(), A()), Seq(OpenBrace, a(), Sp, InMacro, Sp,
                        Arrow(Nat(), A()), Sp, Mid, Sp, C("IsSolution", p(), a()), CloseBrace))),
                "The subtype consists of exactly the full sequences satisfying the alternating recurrence.",
                DescribeRole.Definition),
            Node("initialValues", "All freely chosen initial vectors",
                Domain(Seq(C("initialValues", p(), A()), Sp, Colon, Sp, S(), Sp, Sim, Sp,
                    Arrow(C("Fin", Sub(p(), D(1))), A()))),
                "The equivalence uses a sign twist and fills the single dependent coordinate of a zero-sum "
                + "word. Its inverse constructs the original solution for each freely chosen initial vector.",
                DescribeRole.Definition),
            Node("initialValues_apply", "The original initial coordinates",
                Domain(All([B("a", S()), B("i", C("Fin", Sub(p(), D(1))))],
                    E(C("initialValues", a(), F.Id("i")), C("eval", a(), C("val", F.Id("i")))))),
                "The equivalence evaluates the original sequence at the initial index.", DescribeRole.Theorem),
            Node("shift", "Advancing actual time",
                All([B("p", Nat()), B("A", Group()), B("k", Nat()), B("a", S()), B("n", Nat())],
                    E(C("eval", C("shift", k(), a()), n()), C("eval", a(), Add(n(), k())))),
                "Translation preserves the recurrence because the recurrence holds in every window.",
                DescribeRole.Definition),
            Node("solution_periodic", "Pure periodicity from index zero",
                Domain(All([B("a", S())], C("Periodic", a(), Mul(D(2), p())))),
                "The sign twist converts the vanishing alternating window sum to a vanishing ordinary "
                + "window sum. Subtracting consecutive windows makes the twisted sequence p-periodic. "
                + "The original sequence is consequently 2p-periodic.", DescribeRole.Theorem),
            Node("periodSetoid", "The recurrence period relation",
                Domain(E(C("periodSetoid", p(), A()), C("comap", C("orbitRel",
                    Seq(C("ZMod", D(2)), Sp, Times, Sp, C("ZMod", p())), C("Words", p(), A())),
                    C("solutionWords", p(), A())))),
                "Words(p,A) consists of residue-indexed zero-sum words. The equivalence solutionWords "
                + "takes the sign-twisted sequence on residues. The action of (e,t) multiplies by the sign "
                + "of e and translates indices by t. The setoid pulls its orbit relation back along this equivalence.",
                DescribeRole.Definition),
            Node("periodSetoid_iff", "Equivalence with actual time shifts",
                Domain(Imp(C("Coprime", D(2), p()), All([B("a", S()), B("b", S())],
                    Equivalent(Rel(), Ex([B("k", Nat())], E(C("shift", k(), a()), b())))))),
                "Chinese remaindering shows that every signed rotation is realized by an actual shift "
                + "when two and p are coprime.", DescribeRole.Theorem),
            Node("Periods", "The quotient of solutions",
                Domain(E(C("Periods", p(), A()), C("quotient", S(), C("periodSetoid", p(), A())))),
                "Each quotient element represents one period class.", DescribeRole.Definition),
            Node("leastPeriod", "Least positive period",
                All([B("p", Nat()), B("A", Group()), B("a", S())],
                    E(L(a()), C("minimalPeriod", C("shift", D(1)), a()))),
                "Mathlib minimalPeriod of the one-step shift is used. When p is nonzero the "
                + "sequence has a positive period.", DescribeRole.Definition),
            Node("leastPeriod_dvd_iff", "Characterization of every period",
                All([B("p", Nat()), B("A", Group()), B("a", S()), B("k", Nat())],
                    Equivalent(Divides(L(a()), k()), C("Periodic", a(), k()))),
                "A shift fixes a solution exactly when its offset is a period of the underlying sequence.",
                DescribeRole.Theorem),
            Node("leastPeriod_pos", "Positive least period",
                Domain(All([B("a", S())], Less(D(0), L(a())))),
                "The period 2p is positive.", DescribeRole.Theorem),
            Node("periodSetoid_iff_cyclicBlock", "Cyclic shifts of the actual least blocks",
                Domain(Imp(C("Coprime", D(2), p()), All([B("a", S()), B("b", S())],
                    Equivalent(Rel(), And(E(L(a()), L(b())),
                        Ex([B("k", Nat())], And(Less(k(), L(a())),
                            All([B("n", Nat())], Imp(Less(n(), L(a())),
                                E(C("eval", b(), n()), C("eval", a(),
                                    C("mod", Add(n(), k()), L(a()))))))))))))),
                "Advancing an already purely periodic sequence preserves its least period. Equality "
                + "of the two cyclic blocks then extends to every index by least periodicity. This "
                + "identifies the quotient with the distinct period words over all initial vectors.",
                DescribeRole.Theorem),
            Node("periodCount", "Counting recurrence period classes",
                All([B("p", Nat()), B("m", Nat())], Imp(C("Prime", p()),
                    E(C("periodCount", p(), m()), C("card", C("Periods", p(), C("ZMod", m())))))),
                "The proof of primality supplies the nonzero instance for p. The cardinality counts "
                + "the quotient of all actual solutions modulo m.", DescribeRole.Definition),
            Node("conjecture_two", "Uniform count for Conjecture 2",
                PrimeDomain(E(Mul(Mul(D(2), p()), C("periodCount", p(), m())),
                    Add(Add(Pow(m()), Mul(Sub(p(), D(1)), Add(D(1), C("gcd", p(), m())))),
                        Pow(C("gcd", D(2), m()))))),
                "The identity fixes all m^(p-1) words. Every nonidentity pure rotation fixes "
                + "exactly gcd(p,m) constant zero-sum words. Negation fixes gcd(2,m)^(p-1) "
                + "words. A nontrivial rotation composed with negation fixes only zero. "
                + "The finite additive-action orbit count formula applied to these four classes "
                + "gives the equality, also for the zero ring modulo one.", DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("pudelko-phi2p-period-count"),
                    ResolutionKind.Proved)),
            Node("equation_five", "The four divisibility cases of equation (5)",
                PrimeDomain(E(C("rat", C("periodCount", p(), m())),
                    C("if", Divides(p(), m()),
                        C("if", Divides(D(2), m()), Both(), PrimeOnly()),
                        C("if", Divides(D(2), m()), TwoOnly(), Neither())))),
                "The function if selects its second argument when the condition holds and its third "
                + "otherwise. All arithmetic on the right is rational, with m and p coerced. The "
                + "worked example in the paper selects the joint row when both divisibilities hold. "
                + "The first and second rows apply exclusively and the fourth covers moduli coprime to both.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create("pudelko-phi-two-p-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula PrimeDomain(Formula body) => All([B("p", Nat()), B("m", Nat())],
        Imp(And(And(C("Prime", p()), C("Odd", p())), Less(D(0), m())), body));
    private static Formula Domain(Formula body) => All([B("p", Nat()), B("A", Group())],
        Imp(Less(D(0), p()), body));
    private static Formula Both() => Add(Add(Add(
        Fr(Add(Sub(Sub(Pow(m()), Pow(D(2))), p()), D(1)), Mul(D(2), p())), D(1)),
        Fr(Sub(p(), D(1)), D(2))), Fr(Sub(Pow(D(2)), D(1)), p()));
    private static Formula PrimeOnly() => Add(Add(
        Fr(Sub(Pow(m()), p()), Mul(D(2), p())), D(1)), Fr(Sub(p(), D(1)), D(2)));
    private static Formula TwoOnly() => Add(Add(
        Fr(Sub(Pow(m()), Pow(D(2))), Mul(D(2), p())), D(1)), Fr(Sub(Pow(D(2)), D(1)), p()));
    private static Formula Neither() => Add(Fr(Sub(Pow(m()), D(1)), Mul(D(2), p())), D(1));
    private static Formula Pow(Formula x) => new Formula.Power(x, Parenthesized(Sub(p(), D(1))));
    private static Formula Fr(Formula x, Formula y) => new Formula.Fraction(x, y);
    private static Formula Rel() => C("related", C("periodSetoid", p(), A()), a(), b());
    private static Formula L(Formula x) => C("leastPeriod", x);
    private static Formula S() => C("Solutions", p(), A());
    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Group() => F.Id("AddCommGroupType");
    private static Formula p() => F.Id("p");
    private static Formula m() => F.Id("m");
    private static Formula A() => F.Id("A");
    private static Formula a() => F.Id("a");
    private static Formula b() => F.Id("b");
    private static Formula k() => F.Id("k");
    private static Formula n() => F.Id("n");
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula.BoundVariable B(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula All(Formula.BoundVariable[] vs, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. vs], body);
    private static Formula Ex(Formula.BoundVariable[] vs, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists, [.. vs], body);
    private static Formula Parenthesized(Formula x) => Seq(Open, x, Close);
    private static Formula E(Formula x, Formula y) => Seq(x, Sp, Eq, Sp, y);
    private static Formula Add(Formula x, Formula y) => Seq(x, Sp, Plus, Sp, y);
    private static Formula Sub(Formula x, Formula y) => Seq(x, Sp, Minus, Sp, y);
    private static Formula Mul(Formula x, Formula y) => Seq(Parenthesized(x), Sp, Cdot, Sp, Parenthesized(y));
    private static Formula Less(Formula x, Formula y) => Seq(x, Sp, Lt, Sp, y);
    private static Formula And(Formula x, Formula y) => Seq(Parenthesized(x), Sp, Land, Sp, Parenthesized(y));
    private static Formula Imp(Formula x, Formula y) => Seq(Parenthesized(x), Sp, Implies, Sp, Parenthesized(y));
    private static Formula Equivalent(Formula x, Formula y) => Seq(Parenthesized(x), Sp, Iff, Sp, Parenthesized(y));
    private static Formula Arrow(Formula x, Formula y) => Seq(x, Sp, To, Sp, y);
    private static Formula Divides(Formula x, Formula y) => Seq(x, Sp, Mid, Sp, y);
}
