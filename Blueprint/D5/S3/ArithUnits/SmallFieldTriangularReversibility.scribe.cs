using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class SmallFieldTriangularReversibilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithUnits/SmallFieldTriangularReversibility.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/nhan2026infinitelowertriangular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Six-periodic witnesses to the two small-field cases of triangular reversibility.",
        H("Triangular reversibility over the two smallest fields"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-periodic-reversal"),
                DeclarationHandle.Create(Prefix + "SixPeriodicReversal"),
                H("Six-periodic triangular reversal in the column-finite group"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let V be the finitely supported sequences over F indexed by the natural numbers. "
                    + "A and P are F-linear automorphisms of V. For either automorphism M, the entry "
                    + "at row i and column j is coordinate i of M applied to the jth standard basis vector. "
                    + "Both entries vanish whenever i < j, and the diagonal entries of A are one. "
                    + "Adding six to both indices leaves each entry of each matrix unchanged. "
                    + "Conjugating A by P gives its inverse. For every pair B and C of F-linear "
                    + "automorphisms of V with B² = C² = 1, their product differs from A. "
                    + "These quantifiers include the full group, and all automorphisms and their inverses "
                    + "act on the finitely supported sequences. Adding one to a coordinate index gives "
                    + "the positive indexing used in the paper."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("two-small-fields"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The cases over F₂ and F₃"),
                StatementSource.FromAuthor(Disp(Seq(
                    PropAt(2), Sp, Land, Sp, PropAt(3)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The paragraph immediately after Theorem A on printed p. 2 says that the "
                        + "theorem “applies over every field with at least four elements, including all "
                        + "algebraically closed fields, but leaves the cases F₂ and F₃ open.”")),
                    Paragraph(Text(
                        "Write x = t² and identify the Laurent space with two coordinates over F[x,x⁻¹]. "
                        + "Use u = x over F₂ and u = x − 1 over F₃. The two-by-two Laurent operator and "
                        + "its inverse sum to a scalar. Commutation with that scalar makes every "
                        + "F-linear reverser Laurent-linear. The determinant of an invertible commuting "
                        + "matrix cannot have x-exponent −1 or 1. An involutory reverser composed "
                        + "with the inverse of multiplication by t would give a commuting matrix "
                        + "with determinant of exponent −1.")),
                    Paragraph(Text(
                        "Put w = u²x − (u − 1)², f = ut + (u − 1), and h = w/x. The ordered basis "
                        + "consists of hᵏ times the block (1,t,t²,f,tf,t²f), in order for k = 0,1,… . "
                        + "The operators commute with multiplication by h, which shifts the basis "
                        + "six positions. The field-specific first blocks give lower triangularity "
                        + "and unit diagonal for A. The reverser is multiplication by t⁷ over F₂ "
                        + "and by t¹³ over F₃. Four-periodicity in these two fields remains open."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("nhan-2026-small-field-triangular-reversibility"),
                    ResolutionKind.Proved)))));

    private static Formula PropAt(byte p) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("SixPeriodicReversal"))),
            [new Formula.Apply(Seq(Operatorname, Grp(F.Id("ZMod"))), [D(p)])]);
}
