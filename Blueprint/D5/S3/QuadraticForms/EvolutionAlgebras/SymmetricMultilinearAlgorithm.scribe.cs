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
    private static readonly Formula FieldSizeBound =
        new Formula.Relation(V("m"), FormulaRelationOperator.LessThanOrEqual, V("q"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Evaluation spans give finite symmetric multilinear algorithms over infinite fields and an exact criterion over finite fields.",
        H("Evaluation spans for symmetric multilinear algorithms"),
        Blocks(
            Describe.Lean(DescribeId.Create("product"), DeclarationHandle.Create(Module + ".Product"),
                H("A multilinear operation with a common source"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a field K and K-vector spaces V and W, Product K V W m is a K-multilinear "
                    + "map from m copies of V into W. The spaces may live in independent universes. "
                    + "The existence theorems assume finite dimension only for V."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("symmetric"), DeclarationHandle.Create(Module + ".IsSymmetric"),
                H("Symmetry in the slots"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "IsSymmetric μ says that precomposing the input tuple with any permutation of Fin m "
                    + "leaves its value under μ unchanged."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("algorithm"), DeclarationHandle.Create(Module + ".HasAlgorithm"),
                H("Finite symmetric multilinear algorithms"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text(
                    "HasAlgorithm μ asserts a finite family of linear forms on V and a vector weight in W "
                    + "for each form. For every input tuple, evaluate each form on all slots, multiply the "
                    + "scalars, multiply that term's weight by the resulting scalar, and sum the vectors. "
                    + "The same forms and weights serve every tuple."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchange-tuple"), DeclarationHandle.Create(Module + ".exchangeTuple"),
                H("A slot decomposition"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Randriambololona),
                Blocks(Paragraph(Text(
                    "Given an equivalence from Fin m to Fin q ⊕ (Unit ⊕ Fin r), the first block receives q "
                    + "copies of u, the singleton receives v, and the last block receives the tuple z."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exchange"), DeclarationHandle.Create(Module + ".FrobeniusExchange"),
                H("Frobenius exchange"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text(
                    "For every such slot decomposition and inputs u, v, z, exchanging u and v across "
                    + "the repeated and singleton blocks gives the same value. With q equal to the "
                    + "field size, this is Appendix A.5 for symmetric maps. When m ≤ q there is "
                    + "no slot decomposition and the condition holds vacuously."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("one-split"), DeclarationHandle.Create(Module + ".frobeniusExchange_iff_on_split"),
                H("One slot decomposition suffices"), StatementSource.FromAuthor(F.Disp(Iff(Exchange, OnSplit(ProductValue, V("e"), V("r"))))),
                AssessedProvenance.FromRepo(Randriambololona),
                Blocks(Paragraph(Text(
                    "Fix e from Fin m to Fin q ⊕ (Unit ⊕ Fin r) and assume IsSymmetric μ. All decompositions "
                    + "have the same residual arity by cardinality of the finite slots. "
                    + "Composing their equivalences gives a slot permutation. Symmetry transports the identity "
                    + "from the chosen decomposition to each other one. The forward direction specializes "
                    + "the definition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exchange-necessary"),
                DeclarationHandle.Create(Module + ".frobeniusExchange"),
                H("Every algorithm satisfies exchange over a finite field"), StatementSource.FromAuthor(F.Disp(Imp(Algorithm, Exchange))),
                AssessedProvenance.FromLiterature(Randriambololona),
                Blocks(Paragraph(Text(
                    "Let q be the cardinality of the finite field K. For each linear form ℓ the two scalar coefficients have factors ℓ(u) raised to q "
                    + "times ℓ(v), or ℓ(v) raised to q times ℓ(u), with the same product from the residual "
                    + "slots. Raising a field element to q fixes it. This direction uses neither finite "
                    + "dimension nor a separate symmetry hypothesis."))), DescribeRole.Theorem),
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
                    + "to individual maps above the field-size bound."))), DescribeRole.Theorem))));
}
