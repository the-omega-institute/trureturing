using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class SymmetricMultilinearAlgorithmDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/EvolutionAlgebras/SymmetricMultilinearAlgorithm";
    private static readonly LibraryNoteRef Randriambololona =
        LibraryNoteRef.Create("D5/L/QuadraticForms/randriambololona2015products");

    private static Formula V(string name) => F.Id(name);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Seq(F.Operatorname, F.Grp(V(name))), [.. arguments]);
    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Imp(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula OnSplit(Formula product, Formula split, Formula arity)
    {
        var source = V("V");
        var tail = new Formula.TypeArrow(Call("Fin", arity), source);
        Formula Tuple(string u, string v) => Call("exchangeTuple", split, V(u), V(v), V("z"));
        return All("u", source, All("v", source, All("z", tail,
            Eq(Apply(product, Tuple("u", "v")), Apply(product, Tuple("v", "u"))))));
    }

    private static readonly Formula ProductValue = F.Mu;
    private static readonly Formula Symmetry = Call("IsSymmetric", ProductValue);
    private static readonly Formula Algorithm = Call("HasAlgorithm", ProductValue);
    private static readonly Formula Exchange = Call("FrobeniusExchange", V("q"), ProductValue);
    private static readonly Formula Envelope = Call("HasFiniteEvolutionEnvelope", ProductValue);
    private static readonly Formula HamelEmbedding = Call("HamelEvolutionEmbedding", ProductValue);
    private static readonly Formula MinimumArity =
        new Formula.Relation(F.D(2), FormulaRelationOperator.LessThanOrEqual, V("m"));
    private static readonly Formula FieldSizeBound =
        new Formula.Relation(V("m"), FormulaRelationOperator.LessThanOrEqual, V("q"));

    private static DocumentBlock DescribeEmbedding(string id, string name, string title, Formula formula, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.FromAuthor(F.Disp(formula)), AssessedProvenance.FromRepo(Randriambololona),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Evaluation spans give the exact field-size threshold and individual Frobenius criterion for evolution embeddings.",
        H("Exact criteria for multilinear evolution embeddings"),
        Blocks(
            Paragraph(Text(
                "The source V and codomain W are vector spaces over K in independent universes. "
                + "Only the source is assumed finite-dimensional in the existence theorems. "
                + "MultilinearEvolution defines the shared symmetry, algorithm and exchange predicates "
                + "and proves that every algorithm satisfies exchange over a finite field.")),
            Describe.Lean(DescribeId.Create("one-split"), DeclarationHandle.Create(Module + ".frobeniusExchange_iff_on_split"),
                H("One slot decomposition suffices"), StatementSource.FromAuthor(F.Disp(Iff(Exchange, OnSplit(ProductValue, V("e"), V("r"))))),
                AssessedProvenance.FromRepo(Randriambololona),
                Blocks(Paragraph(Text(
                    "Fix e from Fin m to Fin q ⊕ (Unit ⊕ Fin r) and assume IsSymmetric μ. All decompositions "
                    + "have the same residual arity by cardinality of the finite slots. "
                    + "Composing their equivalences gives a slot permutation. Symmetry transports the identity "
                    + "from the chosen decomposition to each other one. The forward direction specializes "
                    + "the definition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("infinite"), DeclarationHandle.Create(Module + ".hasAlgorithm_of_infinite"),
                H("Every symmetric map over an infinite field has an algorithm"), StatementSource.FromAuthor(F.Disp(Imp(Symmetry, Algorithm))),
                AssessedProvenance.FromRepo(Randriambololona),
                Blocks(Paragraph(Text(
                    "Let K be infinite. Choose a finite basis for V and index the data by the multiplicities of basis tuples. "
                    + "Symmetry gives a well-defined vector value for each multiplicity function. A linear "
                    + "form annihilating the scalar evaluation vectors would give a homogeneous polynomial "
                    + "that vanishes everywhere. Mathlib's homogeneous vanishing theorem forces each "
                    + "coefficient to be zero, so the evaluation vectors span.")),
                    Paragraph(Text(
                    "A finite spanning family expresses each coordinate vector. Combining those scalar "
                    + "coefficients with the vector data produces weights in W. The resulting algorithm and "
                    + "the original map agree on all basis tuples, so Module.Basis.ext_multilinear proves "
                    + "equality. This works in every characteristic, including characteristic two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("through-field-size"),
                DeclarationHandle.Create(Module + ".hasAlgorithm_of_le_card"),
                H("The homogeneous evaluation bound includes the field size"), StatementSource.FromAuthor(F.Disp(Imp(Symmetry, Imp(FieldSizeBound, Algorithm)))),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text(
                    "Assume finite-dimensional V and let q be the cardinality of K. The same homogeneous vanishing theorem applies to total degree m ≤ q over a finite "
                    + "field of size q. Homogeneity gives the endpoint m = q. The algorithm still has "
                    + "arbitrary vector weights in W."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchange-sufficient"),
                DeclarationHandle.Create(Module + ".hasAlgorithm_of_frobenius_exchange"),
                H("Exchange suffices in every finite-field arity"), StatementSource.FromAuthor(F.Disp(Imp(Symmetry, Imp(Exchange, Algorithm)))),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text(
                    "Assume finite-dimensional V and let q be the cardinality of K. Preserve exponent zero "
                    + "and replace each positive exponent a by "
                    + "1 + ((a − 1) mod (q − 1)). Evaluation is unchanged and every reduced exponent "
                    + "is less than q. Mathlib's bounded-degree evaluation theorem gives linear "
                    + "independence of the distinct reduced monomials as functions.")),
                    Paragraph(Text(
                    "Two equal reductions of fixed total degree have the same support and the same "
                    + "total number of blocks of q − 1 remaining above the residues. Moving a block "
                    + "between two supported coordinates preserves the basis value by exchange. These "
                    + "moves connect the two block allocations. This proves the fixed-degree relation "
                    + "used from Appendix A.8, which credits the homogeneous projective vanishing ideal "
                    + "to Mercier and Rolland. The scalar evaluation vectors then interpolate the "
                    + "well-defined vector data on the reduced exponents."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-criterion"),
                DeclarationHandle.Create(Module + ".hasAlgorithm_iff_frobenius_exchange"),
                H("The finite-field algorithm criterion"), StatementSource.FromAuthor(F.Disp(Imp(Symmetry, Iff(Algorithm, Exchange)))),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text(
                    "With q the cardinality of K, the two directions give Appendix A.7 for every symmetric multilinear map from a "
                    + "finite-dimensional source, in every arity. Interpolation handles an arbitrary "
                    + "codomain directly and needs no choice of a codomain basis. The criterion applies "
                    + "to individual maps above the field-size bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finite-envelope"), DeclarationHandle.Create(Module + ".HasFiniteEvolutionEnvelope"),
                H("The finite coordinate envelope"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For some r, the target carrier is the space of K-valued coordinates on Fin r ⊕ Fin (finrank K V). "
                    + "Its symmetric product is natural for the standard basis and the injective linear map preserves "
                    + "the source product. The span of all target products lies in the image. The final coordinates "
                    + "are the dual coordinates of the chosen source basis and have zero diagonal products."))),
                DescribeRole.Definition),
            DescribeEmbedding("infinite-envelope", "hasFiniteEvolutionEnvelope_of_infinite",
                "Finite evolution envelopes over infinite fields", Imp(MinimumArity, Imp(Symmetry, Envelope)),
                "Let K be infinite and V finite-dimensional. Interpolate a symmetric algorithm and apply the finite "
                + "coordinate construction, which puts every target product in the image."),
            DescribeEmbedding("bounded-envelope", "hasFiniteEvolutionEnvelope_of_le_card",
                "Finite evolution envelopes through the field size",
                Imp(MinimumArity, Imp(Symmetry, Imp(FieldSizeBound, Envelope))),
                "For finite K of size q and finite-dimensional V, homogeneous interpolation gives a finite algorithm "
                + "through arity q, including equality. The same coordinate construction supplies the envelope."),
            DescribeEmbedding("envelope-criterion", "hasFiniteEvolutionEnvelope_iff_frobeniusExchange",
                "The finite-envelope criterion", Imp(MinimumArity, Imp(Symmetry, Iff(Envelope, Exchange))),
                "For finite K of size q and finite-dimensional V, a natural-basis embedding forces exchange. "
                + "Conversely exchange gives an algorithm by reduced-exponent interpolation, and the finite "
                + "coordinate construction turns that algorithm into an envelope."),
            DescribeEmbedding("hamel-criterion", "evolutionEmbedding_iff_frobeniusExchange",
                "The arbitrary Hamel embedding criterion", Imp(MinimumArity, Imp(Symmetry, Iff(HamelEmbedding, Exchange))),
                "For finite K of size q and finite-dimensional V, HamelEvolutionEmbedding denotes the existence "
                + "of a symmetric product on a target of universe max u e with a natural Hamel basis indexed in "
                + "universe i and an injective linear product-preserving map. The finite-support transfer and "
                + "the algorithm criterion give the equivalence. The target need not be finite-dimensional."),
            DescribeEmbedding("uniform-finite-threshold", "all_symmetric_products_embed_iff_le_card",
                "Exact uniform threshold over finite fields",
                Imp(MinimumArity, Iff(Call("AllSymmetricProductsHaveFiniteEnvelopes", V("K"), V("m")), FieldSizeBound)),
                "Let K have size q. The left side quantifies over every finite-dimensional source in K's "
                + "universe and every symmetric arity-m product on it. The positive result for individual sources "
                + "allows any universe. For m > q the symmetric coordinate-plane product violates exchange "
                + "and excludes even arbitrary Hamel targets. This includes arity three over the field of size two."))));
}
