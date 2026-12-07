using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaProjectiveDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scalar quotients and the induced action of field automorphisms.",
        H("Projective quotients and scalar twists"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-pglaut"),
                DeclarationHandle.Create(Gid + ".pglAut"),
                H("Automorphisms of the projective quotient"), StatementSource.FromAuthor(Disp(Seq(
                Forall, Open, Word("I"), Word("R"), Colon, Word("Type"), Close, OpenBracket,
                Word("Fintype"), Word("I"), CloseBracket, OpenBracket, Word("DecidableEq"), Word("I"), CloseBracket, OpenBracket,
                Word("CommRing"), Word("R"), CloseBracket, Open, Word("e"), Colon, Word("RingAut"), Open,
                Word("R"), Close, Close, Open, Word("x"), Colon, Word("PGL"), Open,
                Word("I"), Comma, Word("R"), Close, Close, Comma, Word("pglAut"), Open,
                Word("e"), Close, Open, Word("x"), Close, Eq, Word("map"), Open,
                Word("toRingHom"), Open, Word("e"), Close, Comma, Word("x"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Apply the ring automorphism e to matrix entries and pass to projective classes. Scalar units map to scalar units, and the inverse is obtained from the inverse ring automorphism."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("camina-pglaut-mk"),
                DeclarationHandle.Create(Gid + ".pglAut_mk"),
                H("Action on a projective matrix class"), StatementSource.FromAuthor(Disp(Seq(
                Forall, Open, Word("I"), Word("R"), Colon, Word("Type"), Close, OpenBracket,
                Word("Fintype"), Word("I"), CloseBracket, OpenBracket, Word("DecidableEq"), Word("I"), CloseBracket, OpenBracket,
                Word("CommRing"), Word("R"), CloseBracket, Open, Word("e"), Colon, Word("RingAut"), Open,
                Word("R"), Close, Close, Open, Word("g"), Colon, Word("GL"), Open,
                Word("I"), Comma, Word("R"), Close, Close, Comma, Word("pglAut"), Open,
                Word("e"), Close, Open, Word("mk"), Open, Word("g"), Close, Close,
                Eq, Word("mk"), Open, Word("map"), Open, Word("toRingHom"), Open, Word("e"),
                Close, Comma, Word("g"), Close, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Applying the induced automorphism to the projective class of a matrix is the projective class of its entrywise image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-pglaction"),
                DeclarationHandle.Create(Gid + ".pglAction"),
                H("Action of ring automorphisms"), StatementSource.FromAuthor(Disp(Seq(
                Forall, Open, Word("I"), Word("R"), Colon, Word("Type"), Close, OpenBracket,
                Word("Fintype"), Word("I"), CloseBracket, OpenBracket, Word("DecidableEq"), Word("I"), CloseBracket, OpenBracket,
                Word("CommRing"), Word("R"), CloseBracket, Open, Word("e"), Colon, Word("RingAut"), Open,
                Word("R"), Close, Close, Comma, Word("pglAction"), Open, Word("I"), Comma,
                Word("R"), Close, Open, Word("e"), Close, Eq, Word("pglAut"), Open,
                Word("e"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The monoid homomorphism sends each ring automorphism to pglAut of that automorphism."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("camina-pgl-isconj-mk-iff"),
                DeclarationHandle.Create(Gid + ".pgl_isConj_mk_iff"),
                H("Projective conjugacy"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Two projective classes are conjugate exactly when their linear representatives satisfy the conjugacy relation up to a scalar unit."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-card-scalar-mul-card-pgl-image"),
                DeclarationHandle.Create(Gid + ".card_scalar_mul_card_pgl_image"),
                H("Cardinality of a projective image"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("For a finite subgroup of the general linear group containing the scalar units, its order is the product of the scalar unit order and the order of its projective image."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-orderof-pgl-mk-eq-prime"),
                DeclarationHandle.Create(Gid + ".orderOf_pgl_mk_eq_prime"),
                H("Prime order in a scalar quotient"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("A nonscalar linear element whose p-th power is scalar has projective order p when p is prime."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-scalar-twist-eq-one-of-trace-ne-zero"),
                DeclarationHandle.Create(Gid + ".scalar_twist_eq_one_of_trace_ne_zero"),
                H("Trace determines the scalar twist"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Over a domain, if the matrix being conjugated has nonzero trace, the scalar in its projective self-conjugacy equation must be one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-card-scalar-mul-card-pgl-centralizer"),
                DeclarationHandle.Create(Gid + ".card_scalar_mul_card_pgl_centralizer"),
                H("Projective centralizer without scalar twists"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("If every projective self-conjugacy scalar twist is trivial, the linear centralizer order equals the product of the scalar unit order and the projective centralizer order."))),
                DescribeRole.Theorem))));

    private static Formula Word(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
}
