using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.EvolutionAlgebras;

internal sealed class F2MinimalEnvelopeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/EvolutionAlgebras/F2MinimalEnvelope.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuadraticForms/costoya2026commutative");
    private static readonly LibraryNoteRef Survey =
        LibraryNoteRef.Create("D5/L/QuadraticForms/kaygorodov2026evolution");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every two-dimensional commutative bilinear algebra over the two-element field has a "
            + "minimum evolution envelope, unique up to an isomorphism over the source.",
        H("Unique minimal evolution envelopes in dimension two over the two-element field"),
        Blocks(
            Definition("full-envelope", "IsEnvelope", "Evolution envelope", EnvelopeDefinition(),
                "A natural basis is a Hamel basis on which distinct basis vectors multiply to zero. "
                    + "The commutative target has such a basis, and the product-span inclusion is "
                    + "the condition in Costoya, Fernández Ouaridi and Viruel's Definition 3.1."),
            Definition("minimum-envelope", "IsMinimalEnvelope", "Minimum envelope", MinimumDefinition(),
                "The dimension comparison ranges over arbitrary finite-dimensional envelope carriers. "
                    + "Taking coordinates in a basis gives an equivalent minimum over coordinate spaces."),
            Definition("equivalent-over-source", "EquivalentOver", "Equivalence over the source",
                EquivalenceDefinition(), "The linear equivalence preserves the target products and "
                    + "intertwines the two specified source embeddings."),
            Describe.Lean(
                DescribeId.Create("minimum-envelope-existence-and-uniqueness"),
                DeclarationHandle.Create(Prefix + "result"),
                H("Existence and uniqueness over the source"),
                StatementSource.FromAuthor(Disp(ResultStatement())),
                AssessedProvenance.FromRepo(Source, Survey),
                Blocks(
                    Paragraph(Text("Theorems 2.1 and 3.5 of Costoya, Fernández Ouaridi and Viruel "
                        + "give the dimension bound. In a source basis, the three-coordinate "
                        + "construction appends the sum of the two coordinates. The mixed source "
                        + "product gives the third diagonal weight. Subtracting it from each "
                        + "source square before embedding gives the other two weights. The "
                        + "target product span lies in the image, and the first two coordinates "
                        + "recover the input.")),
                    Paragraph(Text("In minimum dimension two the embeddings are themselves "
                        + "isomorphisms. In minimum dimension three, having only two distinct "
                        + "nonzero coordinate restrictions would give a source natural basis. "
                        + "The three restrictions are therefore all the nonzero forms. Match "
                        + "them in order and evaluate the two source squares and the mixed "
                        + "product to recover the three target weights.")),
                    Paragraph(Text("This settles Question 5.8 and the uniqueness clause of survey "
                        + "Question 42 for two-dimensional algebras over the two-element field. "
                        + "Remark 5.7 of the original article gives nonisomorphic minimum "
                        + "envelopes for the complex dual numbers."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("cfv-2026-minimal-evolution-envelope-f2"), ResolutionKind.Proved)))));

    private static DocumentBlock.Describe Definition(
        string id, string name, string title, Formula formula, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(description))), DescribeRole.Definition);

    private static Formula X(string name) => F.Id(name);
    private static Formula Named(string name) => Seq(Operatorname, Grp(X(name)));
    private static Formula Apply(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Named(name), args);
    private static Formula TypeAt(string level) => new Formula.Subscript(Named("Type"), X(level));
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Some(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) =>
        new Formula.Relation(a, op, b);
    private static Formula Eqn(Formula a, Formula b) => Rel(a, FormulaRelationOperator.Equal, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Implies(Formula a, Formula b) =>
        new Formula.Logic(Parens(a), FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, Parens(b));

    private static Formula Field => new Formula.Subscript(Seq(Mathbb, Grp(X("F"))), D(2));
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula A => X("A");
    private static Formula E => X("E");
    private static Formula G => X("G");
    private static Formula Mu => X("mu");
    private static Formula Nu => X("nu");
    private static Formula Xi => X("xi");
    private static Formula Embedding => X("f");
    private static Formula OtherEmbedding => X("g");
    private static Formula Bilin(Formula space) => Call("Bilin", Field, space);
    private static Formula Linear(Formula space) => Call("Lin", Field, A, space);
    private static Formula Rank(Formula space) => Call("dim", space);
    private static Formula FinDim(Formula space) => Call("FinDim", Field, space);
    private static Formula Envelope(Formula product, Formula map) => Call("IsEnvelope", Mu, product, map);
    private static Formula Minimum(Formula product, Formula map) =>
        Apply(new Formula.Subscript(Named("IsMinimalEnvelope"), X("z")), Mu, product, map);
    private static Formula Equivalent =>
        Call("EquivalentOver", Nu, Xi, Embedding, OtherEmbedding);
    private static Formula VectorSpace(Formula space, Formula body) =>
        Instance(Call("AddCommGroup", space), Instance(Call("Module", Field, space), body));
    private static Formula WithSpace(string name, string level, Formula body) =>
        All(name, TypeAt(level), VectorSpace(X(name), body));
    private static Formula Comm =>
        All("x", A, All("y", A, Eqn(Apply(Mu, X("x"), X("y")), Apply(Mu, X("y"), X("x")))));

    private static Formula EnvelopeDefinition()
    {
        var mul = All("x", A, All("y", A, Eqn(Apply(Embedding, Apply(Mu, X("x"), X("y"))),
            Apply(Nu, Apply(Embedding, X("x")), Apply(Embedding, X("y"))))));
        var span = Rel(Call("Sq", Nu), FormulaRelationOperator.SubsetOf, Call("Range", Embedding));
        var conditions = And(Call("Evol", Nu), And(Call("Inj", Embedding), And(Parens(mul), span)));
        var law = Iff(Envelope(Nu, Embedding), conditions);
        var products = All("mu", Bilin(A), All("nu", Bilin(E), All("f", Linear(E), law)));
        return WithSpace("A", "u", WithSpace("E", "v", products));
    }

    private static Formula MinimumDefinition()
    {
        var target = X("H");
        var comparison = Rel(Rank(E), FormulaRelationOperator.LessThanOrEqual, Rank(target));
        var products = All("xi", Bilin(target), All("g", Linear(target),
            Implies(Envelope(Xi, OtherEmbedding), comparison)));
        var competitors = WithSpace("H", "z", Instance(FinDim(target), products));
        var law = Iff(Minimum(Nu, Embedding), And(Envelope(Nu, Embedding), Parens(competitors)));
        return WithSpace("A", "u", WithSpace("E", "v", Instance(FinDim(E),
            All("mu", Bilin(A), All("nu", Bilin(E), All("f", Linear(E), law))))));
    }

    private static Formula EquivalenceDefinition()
    {
        var equiv = X("e");
        var x = X("x");
        var y = X("y");
        var mul = All("x", E, All("y", E, Eqn(Apply(equiv, Apply(Nu, x, y)),
            Apply(Xi, Apply(equiv, x), Apply(equiv, y)))));
        var overSource = All("x", A, Eqn(Apply(equiv, Apply(Embedding, x)), Apply(OtherEmbedding, x)));
        var witness = Some("e", Call("LinEquiv", Field, E, G), And(Parens(mul), Parens(overSource)));
        return WithSpace("A", "u", WithSpace("E", "v", WithSpace("G", "w",
            WithTargets(Iff(Equivalent, witness)))));
    }

    private static Formula WithTargets(Formula body) =>
        All("nu", Bilin(E), All("xi", Bilin(G), All("f", Linear(E), All("g", Linear(G), body))));

    private static Formula ResultStatement()
    {
        var coordinate = new Formula.TypeArrow(Call("Fin", X("n")), Field);
        var existence = Some("n", Nat, Some("nu", Bilin(coordinate), Some("f", Linear(coordinate),
            Minimum(Nu, Embedding))));
        var law = Implies(Minimum(Nu, Embedding), Implies(Minimum(Xi, OtherEmbedding), Equivalent));
        var uniqueness = WithSpace("E", "v", Instance(FinDim(E),
            WithSpace("G", "w", Instance(FinDim(G), WithTargets(law)))));
        return WithSpace("A", "u", All("mu", Bilin(A),
            Implies(Eqn(Rank(A), D(2)), Implies(Comm, And(Parens(existence), Parens(uniqueness))))));
    }
}
