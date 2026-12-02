using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.Hecke;

internal sealed class S3MaskCriterionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/Hecke/S3MaskCriterion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Standard and permutation S3 characters have distinct exact kernels for all-power twist masks.",
        H("The exact kernels of S3 twist masks"),
        Blocks(
            Paragraph(Text(
                "Let S be the permutation group of three letters. On the augmentation basis "
                + "e0-e2, e1-e2, put A(s)[i,j] = [s(j)=i] - [s(2)=i], with i,j in Fin 2 "
                + "embedded in Fin 3. Brackets denote the rational indicator. These matrices "
                + "give the standard two-dimensional rational representation rho. Its character "
                + "chi has values 2, 0, -1 at the identity, transpositions, and three-cycles. "
                + "In particular, chi(s) is nonzero exactly when s has sign one.")),
            Describe.Lean(
                DescribeId.Create("standard-two-dimensional-augmentation-action"),
                DeclarationHandle.Create(Prefix + "standardRepresentation"),
                H("The standard representation acts by the augmentation matrices"),
                StatementSource.FromAuthor(RepresentationFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The underlying vector space is Fin 2 -> Q. The matrix multiplication law "
                    + "is checked for every pair of permutations, so rho is a representation by "
                    + "linear endomorphisms. The character is the trace of those endomorphisms."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("three-dimensional-permutation-character"),
                DeclarationHandle.Create(Prefix + "permutationCharacter"),
                H("The full permutation character restores the trivial summand"),
                StatementSource.FromAuthor(All([B("s", S())],
                    Eq(C("b", F.Id("s")), new Formula.Binary(D(1), FormulaBinaryOperator.Add,
                        C("chi", F.Id("s")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The character b counts the fixed letters and has values 3, 1, 0 on the "
                    + "identity, transpositions, and three-cycles. Its coefficients are nonnegative."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("standard-two-dimensional-trace-character"),
                DeclarationHandle.Create(Prefix + "standardCharacter"),
                H("The standard character is the trace of the actual representation"),
                StatementSource.FromAuthor(All([B("s", S())],
                    Eq(C("chi", F.Id("s")), C("trace", C("rho", F.Id("s")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The trace is the rational linear-map trace on Fin 2 -> Q. "
                    + "It is the fixed-point count of the three-letter action minus one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("all-power-mask-kernel-characterization"),
                DeclarationHandle.Create(Prefix + "mask_vanishes_iff_kernel_inclusion"),
                H("All-power cancellation is equivalent to a kernel inclusion"),
                StatementSource.FromAuthor(CriterionFormula(false)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "G is an arbitrary group and A an arbitrary monoid; pi, u and eta are homomorphisms, with eta "
                        + "valued in the rational units. Every power m, including zero, is included. "
                        + "No surjectivity, finiteness, commutativity, or quadraticity assumption is needed. "
                        + "For necessity, take m=1 on the intersection of the two kernels and use "
                        + "the nonzero even-permutation trace. For sufficiency, apply the kernel "
                        + "inclusion to g^m; an odd permutation already has trace zero.")),
                    Paragraph(Text(
                        "In a proposed nonabelian Dedekind or induced Hecke extension, u models "
                        + "the progression observation and eta the auxiliary twist. Choosing eta "
                        + "equal to sign composed with pi, embedded from integer units into rational units, satisfies the kernel inclusion for every u: "
                        + "the mask then erases the entire standard component at every power. "
                        + "The inspected Dirichlet prime-error term uses this shape of mask, 1-chiK. "
                        + "The present theorem is algebraic. A number-field realization, a Chebotarev "
                        + "argument, the analytic one-sided bound, and the theta-lift estimates remain "
                        + "separate obligations; no generalized Riemann hypothesis is asserted.")),
                    Paragraph(Text(
                        "The standard character and Artin induction are classical. For the "
                        + "L-function interpretation see Kedlaya, Notes on analytic number theory, "
                        + "Chapter 22, https://kskedlaya.org/ant/chap-artin.html. The result here "
                        + "characterizes exactly the information lost by the specified mask."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("permutation-all-power-mask-kernel-characterization"),
                DeclarationHandle.Create(Prefix + "permutation_mask_vanishes_iff_kernel_inclusion"),
                H("The full permutation mask is blind exactly on the observation kernel"),
                StatementSource.FromAuthor(CriterionFormula(true)),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The groups, monoid and homomorphisms have the same scope as above. "
                        + "If pi(g) fixes a letter, its nonzero permutation character detects eta(g) "
                        + "at exponent one. Otherwise pi(g) is a three-cycle; exponent three has "
                        + "character 3 and forces eta(g)^3=1. Cubing is injective over Q, so eta(g)=1. "
                        + "Conversely, the kernel inclusion makes the twist mask zero whenever "
                        + "the observation of the power is one.")),
                    Paragraph(Text(
                        "For a Galois realization, if the observation fixes a cyclotomic field C, "
                        + "the quadratic sign fixes K and eta fixes an auxiliary quadratic field M, "
                        + "the two subgroup inclusions correspond respectively to M contained in KC "
                        + "and M contained in C. This interpretation requires those field identifications. "
                        + "A surviving permutation mask can come entirely from the trivial summand while "
                        + "the standard summand is still erased. Detecting that standard summand therefore "
                        + "still requires excluding M contained in KC. Neither criterion supplies an "
                        + "analytic prime bound or a theta-lift estimate."))),
                DescribeRole.Theorem)),
        []));

    private static Formula.BoundVariable B(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);
    private static Formula All(Formula.BoundVariable[] variables, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll, [.. variables], body);
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Q() => Seq(Mathbb, Grp(F.Id("Q")));
    private static Formula N() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula S() => C("Perm", C("Fin", D(3)));
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Hom(Formula a, Formula b) => C("Hom", a, b);

    private static Formula RepresentationFormula() => All([B("s", S())],
        Eq(C("rho", F.Id("s")), C("toLin", C("A", F.Id("s")))));

    private static Formula CriterionFormula(bool permutation)
    {
        var g = F.Id("g");
        var m = F.Id("m");
        var pi = F.Id("pi");
        var u = F.Id("u");
        var eta = F.Id("eta");
        var G = F.Id("G");
        var A = F.Id("A");
        var left = All([B("g", G), B("m", N())],
            Imp(Eq(Pow(new Formula.Apply(u, [g]), m), D(1)),
                Eq(new Formula.Binary(
                    new Formula.Binary(D(1), FormulaBinaryOperator.Subtract,
                        Pow(C("val", new Formula.Apply(eta, [g])), m)),
                    FormulaBinaryOperator.Multiply,
                    C(permutation ? "b" : "chi", Pow(new Formula.Apply(pi, [g]), m))), D(0))));
        var right = new Formula.Relation(
            permutation ? C("ker", u) :
                C("inf", C("ker", u), C("ker", C("compose", F.Id("sign"), pi))),
            FormulaRelationOperator.SubsetOf, C("ker", eta));
        return All([B("G", C("Group")), B("A", C("Monoid")),
            B("pi", Hom(G, S())), B("u", Hom(G, A)),
            B("eta", Hom(G, C("Units", Q())))],
            new Formula.Logic(left, FormulaLogicOperator.Iff, right));
    }
}
