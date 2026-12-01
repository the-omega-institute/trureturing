using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class OddPrimeRationalEchoDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Start both paths at an integer vector v and write N=v·v for its squared norm. A gate acts on the direct vector x by Cx, and on the second vector y by A²Cy+B²JCy. The integers A and B are fixed across the word. A rational calibration A/B assumes B≠0. The integer recurrence also allows B=0. At each gate C and J are square integer matrices of the same finite dimension and CᵀC=2ᵏI for a nonnegative integer k. In a word the rightmost gate acts first. Let P denote the odd primes and W the finite words in these gates. Write D(w) and E(w) for the terminal vectors of a word w.",
        H("An odd prime forces the terminal overlap to be nonzero"),
        Blocks(Describe.Lean(DescribeId.Create("odd-prime-overlap"),
            DeclarationHandle.Create("D5/S3/Quantum/Dynamics/OddPrimeRationalEcho.odd_prime_overlap_ne_zero"),
            H("For every odd prime and every finite gate word"),
            StatementSource.FromAuthor(Disp(Seq(
                Forall, Sp, F.Id("p"), Sp, InMacro, Sp, F.Id("P"), Comma, Sp, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("W"), Comma, Sp,
                F.Id("p"), Sp, Mid, Sp, F.Id("B"), Comma, Sp,
                F.Id("gcd"), Open, F.Id("p"), Comma, F.Id("A"), Close, Eq, D(1), Comma, Sp, F.Id("gcd"), Open, F.Id("p"), Comma, F.Id("N"), Close, Eq, D(1), Sp, Implies, Sp,
                F.Id("D"), Open, F.Id("w"), Close, Sp, Cdot, Sp, F.Id("E"), Open, F.Id("w"), Close, Sp, Neq, Sp, D(0)))),
            AssessedProvenance.FromRepo(), Blocks(
                Paragraph(Text("Let p be an odd prime dividing B and coprime to A. For every finite word, after n gates each coordinate of the second path is congruent modulo p to (A²)ⁿ times the corresponding coordinate of the direct path. An integer control preserves this coordinate congruence. The return multiplies its surviving term by A², since every coordinate of B²JCy vanishes modulo p.")),
                Paragraph(Text("The Gram identity multiplies the squared norm of the direct path by 2ᵏ at each gate. Writing K for the sum of these exponents, the terminal squared norm is 2ᴷN. The terminal overlap is congruent to A²ⁿ2ᴷN modulo p. If p divides neither A nor N, each factor has nonzero residue. Any positive rescaling of the terminal vectors preserves their nonzero overlap.")),
                Paragraph(Text("For A=4 and B=3, start at (1,1,−1,1). Use twice the same control C=2H, where H sends a quaternion t to utv* with u=(1,1,1,1)/2 and v=(1,1,−1,1)/2, and let J act by left multiplication by i. The direct return is (0,0,0,8) and the second return is (−648,1152,−1152,2048). Their overlap is 16384, congruent to 1 modulo 3. A detector omitting the final coordinate reads zero. If A=B=1 and the common controls are identities, two successive returns from the same input give zero full overlap. For p=3 and A=−2, B=3, the seed (1,2) has squared norm 5, so the obstruction applies. The seed assumption matters even for nonzero input: at A=1, B=3 take (1,2,2), one identity control, and J=diag(−1,0,0). The resulting vectors (1,2,2) and (−8,2,2) have zero inner product. The research derivation is recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7307951150."))),
            DescribeRole.Theorem))));
}
