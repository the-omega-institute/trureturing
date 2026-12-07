using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaConjectureOneDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaConjectureOne";
    private static readonly LibraryNoteRef Literature = LibraryNoteRef.Create("D5/L/Algebra/caminagroups2026fullindex");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The counterexample to the almost simple full-index conjecture.",
        H("Refutation of the almost simple full-index conjecture"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-isalmostsimple"),
                DeclarationHandle.Create(Gid + ".IsAlmostSimple"),
                H("Almost simple groups"), StatementSource.FromAuthor(Disp(Seq(
                Forall, Open, Word("G"), Colon, Word("Type"), Close, OpenBracket, Word("Group"),
                Word("G"), CloseBracket, Comma, Word("IsAlmostSimple"), Open, Word("G"), Close, Iff,
                Open, Exists, Open, Word("S"), Colon, Word("Type"), Close, Open,
                Word("g"), Colon, Word("Group"), Word("S"), Close, Comma, Word("IsSimpleGroup"), Open,
                Word("S"), Close, Land, Neg, Word("IsMulCommutative"), Open, Word("S"), Close,
                Land, Open, Exists, Word("f"), Colon, Open, Word("MonoidHom"), Open,
                Word("G"), Comma, Word("Aut"), Open, Word("S"), Close, Close, Close,
                Comma, Word("Injective"), Open, Word("f"), Close, Land, Word("Inn"), Open,
                Word("S"), Close, Le, Word("range"), Open, Word("f"), Close, Close,
                Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The group G embeds into the automorphism group of a noncommutative simple group S with image containing every inner automorphism of S."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("camina-claim"),
                DeclarationHandle.Create(Gid + ".claim"),
                H("Conjecture 1"), StatementSource.FromAuthor(Disp(Seq(
                Word("claim"), Eq, Open, Forall, Open, Word("G"), Colon, Word("Type"),
                Close, OpenBracket, Word("Group"), Word("G"), CloseBracket, OpenBracket, Word("Finite"), Word("G"),
                CloseBracket, Comma, Word("IsAlmostSimple"), Open, Word("G"), Close, Implies, Open,
                Word("FullIndex"), Open, Word("G"), Close, Lor, Open, Neg, Word("IsSimpleGroup"),
                Open, Word("G"), Close, Land, Word("QuasiCentralPrime"), Open, Word("G"), Comma,
                D(2), Close, Land, Open, Forall, Word("p"), Colon, Seq(Mathbb, Grp(FormulaDsl.Id("N"))),
                Comma, Word("QuasiCentralPrime"), Open, Word("G"), Comma, Word("p"), Close, Implies,
                Word("p"), Eq, D(2), Close, Close, Close, Close))),
                AssessedProvenance.FromLiterature(Literature),
                Blocks(Paragraph(DefinitionDsl.Text("Suppose that G is a finite almost simple group. Then either G is full index or G is not simple and 2 is the only quasi-central prime for G."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("camina-candidate-isalmostsimple"),
                DeclarationHandle.Create(Gid + ".candidate_isAlmostSimple"),
                H("Almost simplicity of the witness"), StatementSource.FromAuthor(Disp(Seq(
                Word("IsAlmostSimple"), Open, Word("Candidate"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Conjugation on the embedded PSL is faithful and contains every inner automorphism of that subgroup."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-candidate-center-eq-bot"),
                DeclarationHandle.Create(Gid + ".candidate_center_eq_bot"),
                H("Trivial centre"), StatementSource.FromAuthor(Disp(Seq(
                Word("center"), Open, Word("Candidate"), Close, Eq, Seq(Perp)))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("A central element acts trivially by conjugation on the PSL image. Faithfulness forces that element to be the identity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-candidate-not-simple"),
                DeclarationHandle.Create(Gid + ".candidate_not_simple"),
                H("Nonsimplicity"), StatementSource.FromAuthor(Disp(Seq(
                Neg, Word("IsSimpleGroup"), Open, Word("Candidate"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The PSL image is a nontrivial normal subgroup contained in the kernel of the projection onto the order-three field factor."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-candidate-counterexample"),
                DeclarationHandle.Create(Gid + ".candidate_counterexample"),
                H("The counterexample and its invariants"), StatementSource.FromAuthor(Disp(Seq(
                Word("Finite"), Open, Word("Candidate"), Close, Land, Word("IsAlmostSimple"), Open, Word("Candidate"),
                Close, Land, Neg, Open, Word("FullIndex"), Open, Word("Candidate"), Close,
                Lor, Open, Neg, Word("IsSimpleGroup"), Open, Word("Candidate"), Close, Land,
                Word("QuasiCentralPrime"), Open, Word("Candidate"), Comma, D(2), Close, Land, Open,
                Forall, Word("p"), Colon, Seq(Mathbb, Grp(FormulaDsl.Id("N"))), Comma, Word("QuasiCentralPrime"), Open, Word("Candidate"),
                Comma, Word("p"), Close, Implies, Word("p"), Eq, D(2), Close,
                Close, Close, Land, Word("center"), Open, Word("Candidate"), Close, Eq,
                Seq(Perp), Land, Neg, Word("IsSimpleGroup"), Open, Word("Candidate"), Close, Land,
                Word("IsLeast"), Open, OpenBrace, Word("S"), Colon, Word("Subgroup"), Word("Candidate"), Bar,
                Word("Normal"), Open, Word("S"), Close, Land, Word("S"), Neq, Seq(Perp),
                CloseBrace, Comma, Word("pslImage"), Close, Land, Word("card"), Open, Word("Candidate"),
                Close, Eq, D(8, 4, 4, 2, 1, 5, 5, 5, 1, 2, 6, 2, 7, 2, 0), Land, Word("card"), Open, Word("centralizer"), Open,
                Word("Candidate"), Comma, Word("inl"), Open, Word("jordanProjective"), Close, Close, Close,
                Eq, D(1, 2, 2, 8, 8), Land, Word("card"), Open, Word("centralizer"), Open, Word("Candidate"),
                Comma, Word("singer"), Close, Close, Eq, D(4, 1, 6, 1), Land, Open,
                Forall, Word("x"), Colon, Word("Candidate"), Comma, D(3), Mid, Word("card"),
                Open, Word("centralizer"), Open, Word("Candidate"), Comma, Word("x"), Close, Close,
                Close, Land, Word("centralizerGcd"), Open, Word("Candidate"), Close, Eq, D(3),
                Land, Word("classSizeLcm"), Open, Word("Candidate"), Close, Eq, Word("card"), Open,
                Word("Candidate"), Close, Slash, D(3), Land, Word("classSizeLcm"), Open, Word("Candidate"),
                Close, Eq, D(2, 8, 1, 4, 0, 5, 1, 8, 3, 7, 5, 4, 2, 4, 0), Land, Open, Forall, Word("p"), Colon,
                Seq(Mathbb, Grp(FormulaDsl.Id("N"))), Comma, Word("QuasiCentralPrime"), Open, Word("Candidate"), Comma, Word("p"), Close,
                Iff, Word("p"), Eq, D(3), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(DefinitionDsl.Text("For an irreducible characteristic cubic in the projective base group, 4161 divides the projective centralizer order. Since 3 divides 4161, this gives the required divisibility by 3 in that case.")),
                    Paragraph(DefinitionDsl.Text("The finite almost simple semilinear group is centre-free and nonsimple, with socle pslImage. Its order is 844215551262720, its Jordan and Singer centralizers have orders 12288 and 4161, and 3 divides every centralizer order. The centralizer gcd is 3 and the class size lcm is the group order divided by 3, namely 281405183754240. Thus full index fails. The only quasi-central prime is 3, so the second alternative fails as well."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("camina-result"),
                DeclarationHandle.Create(Gid + ".result"),
                H("Refutation of Conjecture 1"), StatementSource.FromAuthor(Disp(Seq(
                Neg, Word("claim")))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Apply the conjecture to the finite almost simple group formed by PGL of degree 3 over the field of order 64 and the entrywise fourth Frobenius. Its class size lcm differs from its order, and its unique quasi-central prime is 3."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("camina-et-al-2026-full-index-conjecture-1"),
                    ResolutionKind.Refuted)))));

    private static Formula Word(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
}
