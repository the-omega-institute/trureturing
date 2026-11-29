using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.IcosahedralRotors;

internal sealed class BinaryIcosahedralD5Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/IcosahedralRotors/BinaryIcosahedralD5";

    private static Formula Id(string name) => FormulaDsl.Id(name);

    private static Formula G => Seq(D(2), Id("I"));
    private static Formula A5 => Seq(Id("A"), Underscore, Grp(D(5)));
    private static Formula GElement => Id("g");
    private static Formula HElement => Id("h");
    private static Formula Index => Id("k");
    private static Formula B => Id("b");
    private static Formula Q => Id("q");
    private static Formula C => Id("c");
    private static Formula DConj => Id("d");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The golden half-icosians, their five Hurwitz conjugates, and commutator generation.",
        H("The binary icosahedral group over the golden integers"),
        Blocks(
            Paragraph(Text("Use GoldenInt from D5.S0.Carrier.Ring for the quaternion coefficients. "
                + "Its distinguished generator maps to Mathlib's real golden ratio. "
                + "Write b for the doubled coordinates in the ordered Hamilton basis and q for "
                + "the multiplicative real realization. The first eight doubled coordinates are "
                + "the permutations of (plus or minus 2, 0, 0, 0). The next sixteen are all "
                + "independent sign choices of (1, 1, 1, 1). The last ninety-six are the even "
                + "coordinate permutations of (0, 1, phi minus 1, phi), with all independent "
                + "sign choices for the three nonzero entries.")),
            Result("golden_quaternion_embedding", "Golden coordinates and unit quaternions", Embedding(),
                "The scalar embedding sends a plus b times the golden generator to a plus b times "
                + "the real golden ratio. The irrationality of the golden ratio makes it injective. "
                + "The sum of the squared doubled coordinates is four in each family. For the last "
                + "family, the squares of the two golden entries sum to three. "
                + "Multiplication by either generator satisfies the doubled Hamilton product on each "
                + "of the 120 coordinates. Each element has a word in the two generators, so the "
                + "same product identity holds for arbitrary elements. Inversion changes the signs "
                + "of the three imaginary coordinates."),
            Result("icosahedral_double_cover", "Conjugation on the five Hurwitz configurations", Cover(),
                "Let H(k) be the conjugate of the twenty-four Hurwitz units by the kth power of s, "
                + "for the five indices from zero through four. Write C(g, H(k)) for pointwise "
                + "quaternion conjugation. The action of s is the five-cycle in index order, and "
                + "the action of t is the three-cycle sending 1 to 4, 4 to 2, and 2 to 1. "
                + "Conjugation respects products, and the five sets are distinct. Thus the permutation "
                + "of the five sets defines a homomorphism into the alternating group on the five "
                + "indices. Its kernel contains just the two scalar elements, and its image has "
                + "order sixty, the order of the alternating group."),
            Result("commutator_generation_and_perfection", "A commutator and one conjugate generate both groups",
                Perfection(),
                "The doubled coordinates of s are (phi, phi minus 1, 1, 0). Those of t are "
                + "(1, 1, 1, 1). Put c equal to the commutator of s and t in the order "
                + "s times t times inverse s times inverse t. Put d equal to its conjugate by "
                + "the positive j unit. The two displayed products give back s and t. Their images "
                + "therefore generate the alternating group. Normality puts c and d in the "
                + "commutator subgroup. The alternating group also satisfies Mathlib's perfection "
                + "theorem for at least five letters. The derived series of each group stays "
                + "at the full group."),
            Result("abelian_hom_trivial", "Homomorphisms into abelian groups", Abelian(),
                "A homomorphism to an abelian group kills the designated commutator c and hence "
                + "also its conjugate d. Those two elements generate the group."),
            Result("binary_icosahedral_hom_to_solvable",
                "Every map from the binary icosahedral group to a solvable group has nontrivial kernel",
                SolvableCodomain(G),
                "An injective homomorphism into a solvable group would make the binary icosahedral "
                + "group solvable. Triviality of the kernel is equivalent to injectivity."),
            Result("alternating_five_hom_to_solvable",
                "Every map from the alternating group on five letters to a solvable group has nontrivial kernel",
                SolvableCodomain(A5),
                "An injective homomorphism into a solvable group would make the alternating group "
                + "on five letters solvable. This also rules out a solvable quotient with trivial kernel."))));

    private static DocumentBlock.Describe Result(string name, string heading, Formula statement, string proof) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(heading),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    private static Formula Apply(Formula f, params Formula[] args)
    {
        var terms = new List<Formula> { f, Open };
        for (var i = 0; i < args.Length; i++)
        {
            if (i > 0)
                terms.AddRange([Comma, Sp]);
            terms.Add(args[i]);
        }
        terms.Add(Close);
        return Seq([.. terms]);
    }

    private static Formula Call(string f, params Formula[] args) => Apply(Id(f), args);
    private static Formula Binary(Formula a, Formula op, Formula b) => Seq(a, Sp, op, Sp, b);
    private static Formula Equal(Formula a, Formula b) => Binary(a, Eq, b);
    private static Formula And(Formula a, Formula b) => Binary(a, Land, b);
    private static Formula Parens(Formula a) => Seq(Open, a, Close);
    private static Formula AllOf(string v, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, Id(v), Colon, Sp, type, Close, Comma, Sp, body);
    private static Formula Instance(Formula body) => Seq(OpenBracket, body, CloseBracket, Comma, Sp);
    private static Formula Pair(Formula a, Formula b) => Seq(OpenBrace, a, Comma, Sp, b, CloseBrace);
    private static Formula Mul(Formula a, Formula b) => Binary(a, Cdot, b);
    private static Formula Inv(Formula x) => Seq(x, Caret, Grp(Seq(Minus, D(1))));
    private static Formula Map(Formula x) => Apply(Pi, x);
    private static Formula Top(Formula group) => Seq(Id("Top"), Underscore, Grp(group));

    private static Formula Conjunction(params Formula[] clauses)
    {
        Formula result = clauses[^1];
        for (var i = clauses.Length - 2; i >= 0; i--)
            result = And(clauses[i], result);
        return result;
    }

    private static Formula Embedding()
    {
        Formula g = Apply(B, GElement);
        Formula gh = Apply(B, Mul(GElement, HElement));
        Formula product = AllOf("h", G, Equal(Binary(gh, Plus, gh), Mul(g, Apply(B, HElement))));
        Formula point = Conjunction(
            Equal(Call("NormSq", g), D(4)),
            Equal(Call("NormSq", Apply(Q, GElement)), D(1)),
            Equal(Apply(B, Inv(GElement)), Seq(g, Caret, Grp(Star))),
            Parens(product));
        return And(Call("Injective", Q), Parens(AllOf("g", G, point)));
    }

    private static Formula Cover()
    {
        Formula equivariance = AllOf("g", G, AllOf("k", Seq(Id("Fin"), Sp, D(5)),
            Equal(Call("C", GElement, Call("H", Index)), Call("H", Apply(Map(GElement), Index)))));
        return Conjunction(
            Equal(Call("Card", G), D(1, 2, 0)),
            Call("Injective", Id("H")),
            Parens(equivariance),
            Call("Surjective", Pi),
            Equal(Apply(Ker, Pi), Pair(D(1), Seq(Minus, D(1)))),
            Equal(Call("Card", Apply(Ker, Pi)), D(2)));
    }

    private static Formula Perfection() =>
        Conjunction(
            Equal(Id("s"), Mul(C, DConj)),
            Equal(Id("t"), Mul(Mul(C, DConj), DConj)),
            Equal(Call("Closure", Pair(C, DConj)), Top(G)),
            Equal(Call("Closure", Pair(Map(C), Map(DConj))), Top(A5)),
            Equal(Call("Commutator", G), Top(G)),
            Equal(Call("Commutator", A5), Top(A5)),
            Seq(Neg, Sp, Call("IsSolvable", G)),
            Seq(Neg, Sp, Call("IsSolvable", A5)));

    private static Formula Abelian() =>
        AllOf("A", Id("Type"), Seq(Instance(Call("CommGroup", Id("A"))),
            AllOf("f", Call("MonoidHom", G, Id("A")),
                AllOf("g", G, Equal(Call("f", GElement), D(1))))));

    private static Formula SolvableCodomain(Formula domain) =>
        AllOf("S", Id("Type"), Seq(Instance(Call("Group", Id("S"))),
            Instance(Call("IsSolvable", Id("S"))),
            AllOf("f", Call("MonoidHom", domain, Id("S")),
                And(Seq(Neg, Sp, Call("Injective", Id("f"))),
                    Binary(Apply(Ker, Id("f")), Neq, Perp)))));
}
