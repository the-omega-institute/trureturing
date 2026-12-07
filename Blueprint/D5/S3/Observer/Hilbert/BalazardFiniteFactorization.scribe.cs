using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Hilbert;

internal sealed class BalazardFiniteFactorizationDocument : IScribeDocumentDefinition
{
    private static Formula Sub(string f, Formula x) => Seq(F.Id(f), Underscore, Grp(x));
    private static Formula M => F.Id("M");
    private static Formula Z => F.Id("z");
    private static Formula A => F.Id("a");
    private static Formula E => F.Id("e");
    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula R => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula C => Seq(Mathbb, Grp(F.Id("C")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A complete finite backward recurrence bounds the Dirichlet energy and its rank-one correction.",
        H("Finite Balazard factorization"),
        Blocks(
            Paragraph(Text(
                "Let M be natural, let e and a be real sequences indexed by the natural numbers, "
                + "and let z be a complex sequence with z_0=z_(M+1)=0. Write "
                + "Rec_M(e,a) for a_(j+1)+(3/5)a_(j+2)=e_(j+1) for every 0<=j<M. "
                + "Put B_M(a)=(3/5)sum from j=0 to M of a_(j+1)^2, "
                + "A_M(z)=sum from j=1 to M of |z_j|^2, and Q_M(e,z) equal to "
                + "sum from j=0 to M of |z_(j+1)-z_j|^2 plus "
                + "the squared absolute value of sum from j=1 to M of e_j z_j.")),
            Describe.Lean(
                DescribeId.Create("balazard-exact-recurrence-gram"),
                DeclarationHandle.Create("D5/S3/Observer/Hilbert/BalazardFiniteFactorization.gram_le_sixtyfour_fifteenths_of_recurrence"),
                H("The complete recurrence criterion"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, M, InMacro, N, Comma, Sp,
                    Forall, Sp, E, Comma, A, Colon, N, To, R, Comma, Sp,
                    Forall, Sp, Z, Colon, N, To, C, Comma, Sp,
                    Sub("Rec", M), Open, E, Comma, A, Close, Land, Sp,
                    Sub("B", M), Open, A, Close, Le, D(1), Land, Sp,
                    Sub("z", D(0)), Eq, D(0), Land, Sp,
                    Sub("z", Seq(M, Plus, D(1))), Eq, D(0), Sp, Rightarrow, Sp,
                    Sub("Q", M), Open, E, Comma, Z, Close, Le,
                    Seq(Frac, Grp(D(6, 4)), Grp(D(1, 5))), Sub("A", M), Open, Z, Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Set w_j=z_j+(3/5)z_(j-1) for 1<=j<=M+1. The terminal value "
                    + "is w_(M+1)=(3/5)z_M and remains in the sum. The recurrence gives "
                    + "sum e_j z_j=sum a_j w_j. Expanding the two finite square sums gives "
                    + "D+(5/3)sum |w_j|^2=(64/15)A_M(z), where D is the difference energy. "
                    + "Finite Cauchy-Schwarz and B_M(a)<=1 bound the rank-one term by "
                    + "(5/3)sum |w_j|^2. The real and imaginary components give the complex result. "
                    + "The assertion includes M=0 and makes no sign assumption on e, a or z."))),
                DescribeRole.Theorem))));
}
