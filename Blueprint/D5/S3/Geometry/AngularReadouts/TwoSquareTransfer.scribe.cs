using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class TwoSquareTransferDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much endpoint information survives the rational sum on two attached unit squares?",
        H("The angular transfer across two squares"),
        Blocks(
            Paragraph(Text("Index the 64 depth-three pivots in the native face order. For the three-coordinate pivot p at address i, put fᵢ=(p₁+p₂+p₃)²/‖p‖²−1. An edge with parameter w carries 1+(w−1)(p·q)²/(‖p‖²‖q‖²). Join two terminals by three spine edges of parameter 3. Attach one square to each of the two internal spine sites. Tᵢⱼ sums the product of the eleven edge weights over the eight internal addresses with endpoints i,j fixed. L,R are the four rational parameters in cyclic order on the respective squares.")),
            Describe.Lean(DescribeId.Create("cycle-words-accepted"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/TwoSquareTransfer.weights_accepted"),
                H("The specified rational words pass the block test"),
                StatementSource.FromAuthor(Disp(Seq(Operatorname, Grp(F.Id("accepts")), Open, F.Id("L"), Comma, F.Id("R"), Close, Eq, Operatorname, Grp(F.Id("true"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here L and R are the exact four-entry rational vectors left and right in the Lean source. For these vectors the kernel evaluates the test on a six-by-six rational matrix. It checks every entry against its block representative and checks that the two-by-two matrix of representatives has nonzero determinant."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rational-transfer-checker"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/TwoSquareTransfer.check_sound"),
                H("Every accepted pair gives a nonsingular bilinear formula"),
                StatementSource.FromAuthor(Disp(Seq(
                    Operatorname, Grp(F.Id("accepts")), Open, F.Id("L"), Comma, F.Id("R"), Close, Eq, Operatorname, Grp(F.Id("true")), Sp, Rightarrow, Sp,
                    Exists, Sp, F.Id("a"), Comma, F.Id("b"), Comma, F.Id("c"), Comma, F.Id("d"), Sp, Colon, Sp,
                    F.Id("a"), F.Id("d"), Neq, Sp, F.Id("b"), F.Id("c"), Sp, Land, Sp, Forall, Sp, F.Id("i"), Comma, F.Id("j"), Sp,
                    F.Id("T"), Underscore, Grp(F.Id("ij")), Eq, F.Id("a"), Plus, F.Id("b"), F.Id("f"), Underscore, Grp(F.Id("j")), Plus,
                    F.Id("c"), F.Id("f"), Underscore, Grp(F.Id("i")), Plus, F.Id("d"), F.Id("f"), Underscore, Grp(F.Id("i")), F.Id("f"), Underscore, Grp(F.Id("j"))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The two words are arbitrary elements of the fourth Cartesian power of the rationals. The four coefficients are rational and common to all endpoint pairs. Write the three squared coordinates and the three pairwise products as six features divided by the squared norm. Expanding the squared dot product expresses each raw edge through these features for every rational parameter. Closing a four-edge walk on its starting address gives the diagonal weight of the attached square. Matrix associativity then moves each internal contraction to six coordinates.")),
                    Paragraph(Text("The accepted coefficient matrix is constant on four blocks. The first three features sum to one and the last three sum to half the angular readout. Contract the two block sums at both ends and absorb the factors of two into the four coefficients. The checked determinant remains nonzero after this rescaling."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-transfer-minor"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/TwoSquareTransfer.raw_factor_and_minor"),
                H("The terminal matrix for the specified words has rank two"),
                StatementSource.FromAuthor(Disp(Seq(
                    Open, Exists, Sp, F.Id("a"), Comma, F.Id("b"), Comma, F.Id("c"), Comma, F.Id("d"), Sp, Colon, Sp,
                    F.Id("a"), F.Id("d"), Neq, Sp, F.Id("b"), F.Id("c"), Sp, Land, Sp, Open, Forall, Sp, F.Id("i"), Comma, F.Id("j"), Sp,
                    F.Id("T"), Underscore, Grp(F.Id("ij")), Eq, F.Id("a"), Plus, F.Id("b"), F.Id("f"), Underscore, Grp(F.Id("j")), Plus,
                    F.Id("c"), F.Id("f"), Underscore, Grp(F.Id("i")), Plus, F.Id("d"), F.Id("f"), Underscore, Grp(F.Id("i")), F.Id("f"), Underscore, Grp(F.Id("j")), Close, Close,
                    Sp, Land, Sp, F.Id("T"), Underscore, Grp(D(6, 3), Comma, D(6, 3)), F.Id("T"), Underscore, Grp(D(6, 0), Comma, D(6, 0)),
                    Neq, Sp, F.Id("T"), Underscore, Grp(D(6, 3), Comma, D(6, 0)), F.Id("T"), Underscore, Grp(D(6, 0), Comma, D(6, 3))))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Use the checked left and right words in the preceding theorem. Substituting the four bilinear values into the determinant of the indicated physical minor gives (ad−bc)(f₆₃−f₆₀)². The two native addresses have distinct angular values, so this determinant is nonzero. The bilinear representation bounds the rational rank above by two, and the minor attains this bound."))),
                DescribeRole.Theorem))));
}
