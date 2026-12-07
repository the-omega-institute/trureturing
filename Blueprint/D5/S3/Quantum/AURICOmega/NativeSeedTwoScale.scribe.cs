using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class NativeSeedTwoScaleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/NativeSeedTwoScale";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact cyclic and even-sign quaternion images of one native seed.",
        H("Two exact pair deficiencies within a single bilateral orbit"),
        Blocks(
            Describe.Lean(DescribeId.Create("native-seed-shells"),
                DeclarationHandle.Create($"{Module}.seed_shells"),
                H("The seed and its two conjugation images have a common squared norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integer quaternion numerator (u,v,v,v+w), its cyclic image and the two-sign-flip image all have the same squared norm N=u²+2v²+(v+w)²."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("seed-cyclic-deficiency"),
                DeclarationHandle.Create($"{Module}.cyclic_deficiency"),
                H("The cyclic image has exact homogeneous deficit w²"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtracting the seed-to-cyclic mixed dot from the common shell yields w². When the common squared norm is positive, division by that squared norm gives the normalized scalar deficiency."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("seed-flip-deficiency"),
                DeclarationHandle.Create($"{Module}.even_flip_deficiency"),
                H("The even-sign image has homogeneous deficit 4v²"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same shell minus the seed-to-flipped mixed dot is 4v². When the common squared norm is positive, division by that squared norm gives the second normalized scalar deficiency. Both are positive with the cyclic deficit smaller when 0<|w|<2|v|. In the drifting family |w|/|v|→0 and v²/N→0 give two distinct vanishing scales."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("seed-conjugation-images"),
                DeclarationHandle.Create($"{Module}.exact_conjugation_images"),
                H("Hurwitz rotor conjugation produces both exact images"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiplying on the left by the homogeneous rotor (1,1,1,1) and on the right by its quaternion conjugate gives four times the cyclic image. Its unit normalization is (1,1,1,1)/2. For the unit rotor k the same operation gives the even sign flip exactly."))),
                DescribeRole.Theorem)
        )));
}
