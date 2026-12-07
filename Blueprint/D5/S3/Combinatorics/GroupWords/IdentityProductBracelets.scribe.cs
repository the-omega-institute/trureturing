using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.GroupWords;

internal sealed class IdentityProductBraceletsDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/grinbergmao2024identityproduct");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula X = new Formula.Subscript(F.Id("X"), N);
    private static readonly Formula Dn = new Formula.Subscript(F.Id("D"), N);
    private static readonly Formula Orbits = Seq(Open, X, Sp, Slash, Sp, Dn, Close);
    private static readonly Formula Divisor = F.Id("d");
    private static readonly Formula RotationSum = Seq(
        new Formula.Subscript(Sum, Seq(Divisor, Sp, Mid, Sp, N)),
        Sp, Varphi, Open, Divisor, Close, Sp,
        new Formula.Subscript(F.Id("t"), Divisor), Sp,
        F.Id("q"), Caret, Grp(N, Slash, Divisor, Minus, D(1)));
    private static readonly Formula ReflectionSum = new Formula.Subscript(F.Id("R"), N);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Burnside's lemma counts dihedral orbits of ordered words whose product is the identity.",
        H("Identity-product bracelets"),
        Blocks(
            Describe.Lean(DescribeId.Create("identity-product-bracelet-count"),
                DeclarationHandle.Create("D5/S3/Combinatorics/GroupWords/IdentityProductBracelets.card_orbits"),
                H("Number of identity-product bracelets"),
                StatementSource.FromAuthor(Disp(Seq(D(2), N, Sp, Bar, Orbits, Bar, Sp, Eq, Sp,
                    RotationSum, Sp, Plus, Sp, ReflectionSum))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let G be any finite group and let n be a positive integer. "
                        + "The set Xₙ consists of length-n lists in G whose product in list order is 1. "
                        + "The abstract dihedral group Dₙ of order 2n acts by cyclic shifts and by reversing "
                        + "the list while inverting every entry. In Lean, the paper's right shift is r(−1) "
                        + "and the reverse-and-invert generator is sr(0).")),
                    Paragraph(Text("Write q for the size of G, tⱼ for the number of g in G with gʲ = 1, "
                        + "and dₖ for gcd(n,k). For each k from 0 through n − 1, the rotation sum "
                        + "includes the number of roots of exponent n/dₖ times q to the power dₖ − 1. "
                        + "A word fixed by the shift is a repeated block of length dₖ. Its ordered block product "
                        + "must have (n/dₖ)-th power 1. Choosing this product and the first dₖ − 1 letters "
                        + "uniquely determines the last letter.")),
                    Paragraph(Text("The divisor sum groups shifts by additive order d. For each divisor d of n, "
                        + "the φ(d) coprime residues modulo d index the shifts of order d, whose gcd with n is n/d. "
                        + "Here φ is Euler's totient.")),
                    Paragraph(Text("For odd length n = 2m + 1, first conjugate the reflection by a rotation "
                        + "to sr(0). In those coordinates, choose the first m entries freely. The last m "
                        + "entries are their reverse with each entry inverted, and ordered multiplication "
                        + "forces the middle entry to be 1. Conjugacy transfers the count qᵐ to each "
                        + "reflection, so Rₙ = n qᵐ.")),
                    Paragraph(Text("For positive even length n = 2m, exactly m reflections have no fixed positions "
                        + "and m have two. A reflection of the first kind fixes qᵐ words. "
                        + "For the second kind choose the intervening m − 1 entries, with ordered product u, "
                        + "and a first fixed entry a with a² = 1. The second fixed entry must be u⁻¹ a⁻¹ u, "
                        + "which also squares to 1. Each such reflection contributes t₂ times q to the "
                        + "power m − 1. The sum Rₙ is m times the sum of the two fixed-set sizes.")),
                    Paragraph(Text("Conjugating by a rotation changes the reflection parameter by twice the "
                        + "rotation parameter, up to sign. This gives one reflection class for odd length "
                        + "and two for even length. Burnside's lemma gives the displayed equality, "
                        + "so dividing the numerator by 2n gives the orbit count exactly, including at lengths one and two."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("grinberg-mao-2024-identity-product-bracelets"),
                    ResolutionKind.Proved))), []));
}
