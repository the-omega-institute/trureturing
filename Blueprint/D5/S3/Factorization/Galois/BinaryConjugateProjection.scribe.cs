using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.Galois;

internal sealed class BinaryConjugateProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rank-one binary quadratic operator determines the conjugate projection and sandwich rank.",
        H("Binary conjugate projection"),
        Blocks(
            Paragraph(Text("Let V be any finite-dimensional vector space over GF(2), H and D endomorphisms of V, and B an invertible linear map of V. Products of endomorphisms denote composition, with the rightmost map applied first. Set F=H^2+H+I and write rank for the GF(2)-dimension of the image. Assume rank(F)=1, FD=0, DBF=0, and rank(D)=dim(V)-1.")),
            Describe.Lean(DescribeId.Create("binary-conjugate-projection"),
                DeclarationHandle.Create("D5/S3/Factorization/Galois/BinaryConjugateProjection.conjugate_projection"),
                H("The forced projection and rank obstruction"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Rank("F"), Eq, D(1), Land, Sp, I("FD"), Eq, D(0),
                    Land, Sp, I("DBF"), Eq, D(0), Land, Sp,
                    Rank("D"), Eq, DimV(), Minus, D(1), Close, Rightarrow, Sp,
                    Open, Pow(I("F"), D(2)), Eq, I("F"), Land, Sp,
                    Ker("F"), Eq, Image("D"), Land, Sp,
                    Image("F"), Eq, Ker("DB"), Land, Sp,
                    Rank("DBD"), Eq, Rank("D"), Close))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("H commutes with F, so H preserves the one-dimensional image of F. On any nonzero vector spanning that image, H is multiplication by a scalar c in GF(2). Thus c is 0 or 1 and c^2+c+1=1; F fixes the image and is idempotent.")),
                    Paragraph(Text("FD=0 puts image(D) inside kernel(F). Rank-nullity and the two rank assumptions make their dimensions equal, proving kernel(F)=image(D). Because B is invertible, DB has the same image and rank as D. The relation DBF=0 and rank-nullity then give image(F)=kernel(DB). If DBDx=0, Dx lies both in image(F) and kernel(F). Idempotence forces Dx=0. The converse is immediate, so DBD and D have equal kernels and, by rank-nullity, equal ranks."))),
                DescribeRole.Theorem),
            Paragraph(Text("For the trace comparison in the invertible-difference branch of the Castello et al. arXiv:2501.03802v1 section 9(2) six-term-support problem, take V=GF(2^17) as a binary vector space, write P=A+omega B, Q=C+omega D, and H=B^(-1)A. Once scalar descent and the split-operator dimension argument supply rank(H^2+H+I)=1 and rank(D)=16, the identities PQ=QP=0 yield FD=DBF=0 by coefficient comparison. The theorem then forces rank(DBD)=16. The exact kernel and image conclusions identify the projection onto B^(-1)(kernel(D)) along image(D). This is a conditional linear-algebra obstruction; scalar descent, the rank premises, the Ore coefficient formulas, finite-field encodings and exclusion of particular coefficient fibres require their own evidence. The external open problem is not settled by this theorem.")))));

    private static Formula I(string s) => F.Id(s);
    private static Formula Op(string op, string x) => Seq(F.Operatorname, Grp(I(op)), Open, I(x), Close);
    private static Formula Rank(string x) => Op("rank", x);
    private static Formula Ker(string x) => Op("ker", x);
    private static Formula Image(string x) => Op("im", x);
    private static Formula DimV() => Op("dim", "V");
    private static Formula Pow(Formula x, Formula n) => Seq(x, Caret, Grp(n));
}
