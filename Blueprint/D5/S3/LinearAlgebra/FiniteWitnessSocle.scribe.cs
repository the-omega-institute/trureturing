using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class FiniteWitnessSocleDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/FiniteWitnessSocle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Surjective restrictions to the local socle duals characterize minimality and determine a finite witness.",
        H("Local socles and finite quotient witnesses"),
        Blocks(
            Paragraph(Text("For a finite scheme over a field K, an invertible section module is free of rank one on each local factor. Choose local generators to identify the section module with the regular module of the product. A closed subscheme given by an ideal I then has section module the quotient by I. Changing the generators acts by multiplication by units and preserves the supported socle subspaces.")),
            Node("factor-socle", "Socle supported at a single factor", "factorSocle",
                FactorSocle(), DescribeRole.Definition,
                "The single-coordinate map inserts a vector at index i and is zero in every other factor. The supported socle is the image under this map of the subspace defined by the displayed annihilation condition. Locality is a typeclass hypothesis. The definition applies without a finiteness assumption."),
            Node("minimality", "Minimality detected by restriction to each local socle", "no_proper_quotient_iff",
                Minimality(), DescribeRole.Theorem,
                "The index type is arbitrary. The factors are finite-dimensional and have residue field K via their structure maps. Each supported socle is finite-dimensional as the image of a subspace of its factor. A nonzero ideal has nonzero projection to some local factor. Its last nonzero product with a power of the maximal ideal supplies a nonzero socle vector. Multiplication by the idempotent of that factor places this vector in the original ideal. Conversely, a nonzero common-kernel vector in a supported socle generates a nonzero ideal contained in the common kernel because the residue action is scalar. Dualizing the evaluation pairing gives the test by surjectivity. It is a separate test at every factor. A functional nonzero at both reduced factors gives a minimal line for two reduced points. This line has dimension one and the sum of the two socle duals has dimension two."),
            Node("quotient-span", "Vector span of a quotient", "quotientSpan",
                QuotientSpan(), DescribeRole.Definition,
                "B is the common section algebra after trivializing the invertible sheaf. V is the vector space of ambient linear forms. The map s restricts these forms to B. The annihilator of the inverse image of I is the vector span in the ambient dual. Equivalently, it is the image of the dual of restriction to B modulo I."),
            Node("span-intersection", "Span of the scheme intersection", "quotientSpan_sup_eq_inf",
                SpanIntersection(), DescribeRole.Theorem,
                "For finite embedded schemes, the sum of their ideals in the common union cuts out their scheme intersection. For the surjective restriction map, the additive subgroup preimage-of-sum law makes inverse image preserve this sum. Taking annihilators gives the displayed intersection law. In the projective application, separation through length 2r supplies the surjection for a union of two witnesses of length at most r. This is the algebraic form of Buczyński–Jelisiejew, Lemma 4.7(ii)–(iii), arXiv:1703.02770."),
            Node("unique-witness", "Uniqueness against a competitor of no greater length", "finite_witness_unique",
                UniqueWitness(), DescribeRole.Theorem,
                "The first witness is the kernel quotient of the surjective K-algebra map q. The index type is arbitrary. Each factor is finite-dimensional because the coordinate projection composed with q is a surjective linear map from the finite-dimensional algebra B. Use its product of local factors to test the plane E, then transport E to the ambient dual by the dual of q composed with s. If the competitor also carries this plane, the span-intersection law puts it in the span of the scheme intersection. The sufficient direction of the socle criterion forces the image of the sum of the two ideals under q to vanish. It uses finite-dimensional factors and the separate socle tests alone. This places the first witness inside the competitor. The quotient dimension bound then forces equality of the defining ideals. The substep concerns finite witnesses in a common algebra. The component correspondence in Conjecture 9 of Buczyńska, Buczyński and Gałązka, arXiv:2507.21586v2, also requires the Hilbert scheme, the projective relative Grassmann incidence and the geometry of their images."))));

    private static DocumentBlock Node(string id, string title, string declaration, Formula formula,
        DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Arrow(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);

    private static Formula Product() => Call("DependentProduct", F.Id("A"));
    private static Formula Factor(Formula i) => Call("A", i);
    private static Formula Socle(Formula i) => Call("factorSocle", F.Id("A"), i);
    private static Formula Span(Formula ideal) => Call("quotientSpan", F.Id("s"), ideal);
    private static Formula Dimension(Formula ideal) =>
        Call("finrank", F.Id("K"), Call("Quotient", F.Id("B"), ideal));
    private static Formula Kernel() => Call("ker", F.Id("q"));
    private static Formula Le(Formula left, Formula right) => Seq(left, Sp, Leq, Sp, right);
    private static Formula Mem(Formula element, Formula container) => Seq(element, Sp, InMacro, Sp, container);
    private static Formula Surj(Formula map) => Call("Surjective", map);
    private static Formula SocleTests() =>
        All("i", F.Id("idx"), Surj(Call("dualRestrict", F.Id("E"), Socle(F.Id("i")))));

    private static Formula LocalContext(string indexType, string familyType, Formula body) =>
        All("K", F.Id("Fields"),
            All("idx", F.Id(indexType),
                All("A", Call(familyType, F.Id("K"), F.Id("idx")), body)));

    private static Formula AmbientContext(bool finite, Formula body) =>
        All("B", Call(finite ? "FiniteDimensionalCommAlgebras" : "CommAlgebras", F.Id("K")),
            All("V", Call("VectorSpaces", F.Id("K")),
                All("s", Call("LinearMaps", F.Id("K"), F.Id("V"), F.Id("B")), body)));

    private static Formula ResidueMaps() =>
        All("i", F.Id("idx"), Surj(Call("algebraMap", F.Id("K"), Call("ResidueField", Factor(F.Id("i"))))));

    private static Formula FactorSocle()
    {
        Formula i = F.Id("i"), a = F.Id("a"), x = F.Id("x"), y = F.Id("y");
        Formula killed = All("a", Factor(i),
            Arrow(Mem(a, Call("maximalIdeal", Factor(i))), Equal(Multiply(a, x), D(0))));
        Formula witness = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"),
            Factor(i), new Formula.Logic(Equal(Call("single", i, x), y), FormulaLogicOperator.And, killed));
        return LocalContext("Type", "LocalAlgebraFamilies", All("i", F.Id("idx"),
            All("y", Product(), Iff(Mem(y, Socle(i)), witness))));
    }

    private static Formula Minimality()
    {
        Formula ideal = F.Id("I"), e = F.Id("E");
        Formula descends = Le(e, Call("dualAnnihilator", Call("restrictScalars", F.Id("K"), ideal)));
        Formula minimal = All("I", Call("Ideal", Product()), Arrow(descends, Equal(ideal, F.Id("bot"))));
        return LocalContext("Type", "FiniteDimensionalLocalAlgebraFamilies", Arrow(ResidueMaps(), All("E", Call("Subspaces", F.Id("K"),
            Call("Dual", F.Id("K"), Product())), Iff(minimal, SocleTests()))));
    }

    private static Formula QuotientSpan()
    {
        Formula i = F.Id("I");
        Formula preimage = Call("comap", F.Id("s"), Call("restrictScalars", F.Id("K"), i));
        return All("K", F.Id("Fields"), AmbientContext(false, All("I", Call("Ideal", F.Id("B")),
            Equal(Span(i), Call("dualAnnihilator", preimage)))));
    }

    private static Formula SpanIntersection()
    {
        Formula i = F.Id("I"), j = F.Id("J");
        Formula law = Equal(Span(Call("sup", i, j)), Call("inf", Span(i), Span(j)));
        return All("K", F.Id("Fields"), AmbientContext(false, Arrow(Surj(F.Id("s")),
            All("I", Call("Ideal", F.Id("B")), All("J", Call("Ideal", F.Id("B")), law)))));
    }

    private static Formula UniqueWitness()
    {
        Formula q = F.Id("q"), e = F.Id("E"), j = F.Id("J");
        Formula image = Call("map", Call("dualMap", Call("comp", q, F.Id("s"))), e);
        Formula result = Arrow(SocleTests(), Arrow(Le(image, Span(j)),
            Arrow(Le(Dimension(j), Dimension(Kernel())), Equal(j, Kernel()))));
        Formula competitors = All("E", Call("Subspaces", F.Id("K"), Call("Dual", F.Id("K"), Product())),
            All("J", Call("Ideal", F.Id("B")), result));
        return LocalContext("Type", "LocalAlgebraFamilies", AmbientContext(true, Arrow(Surj(F.Id("s")),
            All("q", Call("AlgebraMaps", F.Id("K"), F.Id("B"), Product()),
                Arrow(Surj(q), competitors)))));
    }
}
