using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class MultilinearEvolutionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/MultilinearEvolution";
    private static readonly LibraryNoteRef Randriambololona =
        LibraryNoteRef.Create("D5/L/QuadraticForms/randriambololona2015products");

    private static Formula X(string name) => F.Id(name);
    private static Formula Name(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Name(name), [.. args]);
    private static Formula And(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Eq(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Not(Formula body) => Seq(Neg, Sp, body);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Some(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Arrow(Formula from, Formula to) => new Formula.TypeArrow(from, to);
    private static Formula Type(Formula level) => new Formula.Subscript(Name("Type"), level);
    private static Formula Instance(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula SomeInstance(Formula type, Formula body) => Seq(Exists, Sp, OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Embedding(Formula mu, Formula nu, Formula f) =>
        And(Call("Injective", f), Call("PreservesProduct", mu, nu, f));

    private static Formula TransferNecessity()
    {
        var k = X("K");
        var v = X("V");
        var e = X("E");
        return All("E", Type(X("e")), Instance(Call("AddCommGroup", e), Instance(Call("Module", k, e),
            All("I", Type(X("i")), All("nu", Call("Product", k, X("m"), e),
                All("b", Call("Basis", X("I"), k, e), All("f", Call("LinearMap", k, v, e),
                    Imp(And(Call("IsNaturalBasis", X("nu"), X("b")), Embedding(X("mu"), X("nu"), X("f"))),
                        Call("HasAlgorithm", X("mu"))))))))));
    }

    private static Formula FiniteTarget()
    {
        var k = X("K");
        var v = X("V");
        var target = Arrow(X("J"), k);
        var f = X("f");
        var nu = X("nu");
        var x = X("x");
        var j = X("j");
        var slot = X("k");
        var form = new Formula.Subscript(X("ell"), j);
        var weight = new Formula.Subscript(X("w"), j);
        var factors = Seq(new Formula.Subscript(Prod, Seq(slot, Sp, InMacro, Sp, Call("Fin", X("m")))),
            Sp, new Formula.Apply(form, [new Formula.Apply(x, [slot])]));
        var expansion = Seq(new Formula.Subscript(Sum, Seq(j, Sp, InMacro, Sp, Call("Fin", X("r")))),
            Sp, Open, factors, Close, Sp, Cdot, Sp, weight);
        var algorithm = All("x", Arrow(Call("Fin", X("m")), v), Eq(new Formula.Apply(X("mu"), [x]), expansion));
        return Imp(algorithm, Some("nu", Call("Product", k, X("m"), target), Some("f", Call("LinearMap", k, v, target),
            And(Call("IsSymmetric", nu), And(Call("IsNaturalBasis", nu, Call("basisFun", k, X("J"))),
            And(Embedding(X("mu"), nu, f), And(
                new Formula.Relation(Call("span", k, Call("range", nu)),
                    FormulaRelationOperator.LessThanOrEqual, Call("range", f)),
                And(All("x", v, All("j", Call("Fin", X("r")),
                        Eq(Call("value", f, X("x"), Call("inl", X("j"))), Call("value", X("ell"), X("j"), X("x"))))),
                    And(All("x", v, All("j", Call("Fin", Call("finrank", k, v)),
                            Eq(Call("value", f, X("x"), Call("inr", X("j"))), Call("coord", X("j"), X("x"))))),
                        All("j", Call("Fin", Call("finrank", k, v)),
                            Eq(Call("diagonal", nu, Call("inr", X("j"))), D(0))))))))))));
    }

    private static Formula Equivalence()
    {
        var k = X("K");
        var e = X("E");
        var nu = X("nu");
        var i = X("I");
        var v = X("V");
        var target = Some("E", Type(Call("max", X("u"), X("e"))),
            SomeInstance(Call("AddCommGroup", e), SomeInstance(Call("Module", k, e),
                Some("nu", Call("Product", k, X("m"), e),
                    And(Call("IsSymmetric", nu),
                        And(Some("I", Type(X("i")), Some("b", Call("Basis", i, k, e),
                                Call("IsNaturalBasis", nu, X("b")))),
                            Some("f", Call("LinearMap", k, v, e), Embedding(X("mu"), nu, X("f")))))))));
        return new Formula.Logic(Call("HasAlgorithm", X("mu")), FormulaLogicOperator.Iff, target);
    }

    private static Formula Obstruction()
    {
        var k = X("K");
        var plane = Arrow(Call("Fin", D(2)), k);
        var product = Call("oneSecondProduct", X("m"));
        var e = X("E");
        var nu = X("nu");
        var f = X("f");
        var noEmbedding = All("E", Type(X("e")), Instance(Call("AddCommGroup", e),
            Instance(Call("Module", k, e), All("I", Type(X("i")), All("nu", Call("Product", k, X("m"), e),
                All("b", Call("Basis", X("I"), k, e),
                    Imp(Call("IsNaturalBasis", nu, X("b")), All("f", Call("LinearMap", k, plane, e),
                        Imp(Call("Injective", f), Not(Call("PreservesProduct", product, nu, f)))))))))));
        return And(Eq(Call("finrank", k, plane), D(2)), And(Call("IsSymmetric", product),
            And(Not(Call("FrobeniusExchange", X("q"), product)), And(Not(Call("HasAlgorithm", product)), noEmbedding))));
    }

    private static DocumentBlock DescribeResult(string id, string name, string title, Formula statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite algorithms characterize evolution embeddings of finite-dimensional multilinear products.",
        H("Symmetric multilinear algorithms and evolution embeddings"),
        Blocks(
            Paragraph(Text("Let K be a field in Lean universe u, m an arity, and V a K-vector space. "
                + "Product(K, m, V) denotes a multilinear map with m copies of V as inputs and output in V. "
                + "A natural Hamel basis annihilates each basis tuple using distinct indices in two slots. "
                + "PreservesProduct means applying f to the source product gives the target product of the mapped tuple.")),
            Describe.Lean(DescribeId.Create("symmetric"), DeclarationHandle.Create(Module + ".IsSymmetric"),
                H("Symmetry in the slots"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Precomposing the input tuple with any permutation of Fin m "
                    + "leaves the value of the multilinear map unchanged. The output space can differ from the input space."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("algorithm"), DeclarationHandle.Create(Module + ".HasAlgorithm"),
                H("Finite symmetric multilinear algorithms"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text("Use a finite family of linear forms on the source and one vector weight in the "
                    + "codomain for each form. On each input tuple, evaluate the form on all slots, multiply the scalars, "
                    + "scale its weight by that product and sum over the forms."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchange-tuple"), DeclarationHandle.Create(Module + ".exchangeTuple"),
                H("A slot decomposition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Randriambololona),
                Blocks(Paragraph(Text("An equivalence from Fin m to Fin q ⊕ (Unit ⊕ Fin r) places q copies of u "
                    + "in the first block, v in the singleton, and the inputs z in the remaining slots."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchange"), DeclarationHandle.Create(Module + ".FrobeniusExchange"),
                H("Frobenius exchange"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text("For every such decomposition and inputs u, v, z, swapping u and v preserves "
                    + "the value. At the field cardinality q this gives Appendix A.5 for symmetric maps. "
                    + "The condition is vacuous for m ≤ q."))), DescribeRole.Definition),
            DescribeResult("map-exchange-tuple", "comp_exchangeTuple", "Mapping an exchange tuple",
                Eq(Call("compose", X("b"), Call("exchangeTuple", X("e"), X("u"), X("v"), X("z"))),
                    Call("exchangeTuple", X("e"), Call("value", X("b"), X("u")), Call("value", X("b"), X("v")),
                        Call("compose", X("b"), X("z")))),
                "At each slot, its image under the splitting equivalence determines whether to use the map of the "
                + "repeated value, of the singleton value or of the selected tail entry."),
            DescribeResult("has-algorithm-of-embedding", "hasAlgorithm_of_embedding", "Recovering an algorithm from a Hamel embedding",
                TransferNecessity(),
                "Assume m ≥ 2 and V finite-dimensional. Take the union of the supports of the images of a source basis. "
                + "All embedded inputs have coordinates in that finite set. Multilinear expansion retains only constant "
                + "basis tuples, and a linear left inverse sends the surviving target weights back to V. "
                + "The carrier E and index I have independent universes and may have arbitrary dimension and cardinality."),
            DescribeResult("finite-envelope-of-algorithm", "finite_envelope_of_algorithm", "Finite coordinate target of an algorithm",
                FiniteTarget(),
                "Assume m ≥ 2 and V finite-dimensional. Supply linear forms ℓ indexed by Fin r and weights w in V "
                + "satisfying the displayed expansion. Take J to be the disjoint sum of Fin r and Fin (finrank K V). "
                + "In the formula, coord denotes the source basis coordinates, basisFun is the standard "
                + "basis, diagonal evaluates ν on its constant basis tuple, and value is function application. The first "
                + "coordinates are the algorithm forms. The remaining coordinates come from the dual basis and force "
                + "injectivity. Their diagonal products are zero. Each of the first r diagonal products is the image "
                + "of its algorithm weight, so every target product lies in the image."),
            DescribeResult("has-algorithm-iff-embedding", "hasAlgorithm_iff_embedding", "Equivalence for finite-dimensional sources",
                Equivalence(),
                "Assume m ≥ 2 and V finite-dimensional. The finite coordinate target can be lifted to the stated carrier universe and its basis can be reindexed "
                + "independently. The reverse direction uses the finite union of supports at the given carrier and index levels."),
            Describe.Lean(DescribeId.Create("algorithm-frobenius-exchange"),
                DeclarationHandle.Create(Module + ".frobeniusExchange"),
                H("Frobenius exchange for algorithms"),
                StatementSource.FromAuthor(Disp(Imp(Call("HasAlgorithm", X("mu")),
                    Call("FrobeniusExchange", X("q"), X("mu"))))),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text("Here q is the finite field size. In each algorithm summand the scalar "
                    + "factors agree by a^q = a and b^q = b. The statement applies to arbitrary source "
                    + "and output modules over K in every arity."))), DescribeRole.Theorem),
            DescribeResult("frobenius-exchange-of-embedding", "frobeniusExchange_of_embedding", "Frobenius exchange for Hamel embeddings",
                Imp(And(Call("IsNaturalBasis", X("nu"), X("b")), Embedding(X("mu"), X("nu"), X("f"))), Call("FrobeniusExchange", X("q"), X("mu"))),
                "For a field of size q, expand the two input tuples over the union of their finite coordinate supports. "
                + "The two coefficients at each basis index agree by the scalar identity. Multiplicativity and injectivity "
                + "transfer exchange to the source. This argument permits an infinite-dimensional source and independent "
                + "target carrier and basis-index universes, in every arity."),
            DescribeResult("finite-field-obstruction", "finite_field_obstruction", "A counterexample above the field size",
                Obstruction(),
                "Let q be the size of K and m > q. Sum the monomials taking the second coordinate in one slot and the first "
                + "coordinate in all others, with output along the first basis vector. Permutations reindex the summands. "
                + "With u the first basis vector, v the second and all remaining inputs equal to u, the exchange tuples "
                + "evaluate to u and zero. The second tuple has q copies of v, and every field has q ≥ 2. The two "
                + "necessity results exclude algorithms and embeddings. At q = 2 the first excluded arity is three."),
            Paragraph(Text("SymmetricMultilinearAlgorithm proves the interpolation results that give the "
                + "positive embedding direction and the exact classification. The broad refutation is recorded "
                + "in FourAryFrobeniusObstruction.")))));
}
