using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesTwelveElementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesTwelveElement";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting the spike tip gives a rank-six witness for the size question.",
        H("A twelve-element orientable matroid requiring characteristic two"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("same-endpoint-columns"),
                DeclarationHandle.Create(Module + ".columns_eq_orientation_columns"),
                H("The two endpoint labelings give the same columns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The matroid represents an endpoint by its leg index and its first or second endpoint flag. The "
                            + "sign function uses the interleaved order a₁, b₁, continuing through a₆, b₆. Under this "
                            + "bijection, the field columns of the two constructions agree in every coordinate."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("endpoint-sign-detects-basis"),
                DeclarationHandle.Create(Module + ".chi_ne_zero_iff_isBase"),
                H("Exactly the bases have nonzero sign"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For an injective ordered six-tuple, the sign of the relabeled endpoints is nonzero exactly when "
                            + "its range is a basis of the column matroid. Apply "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesSupport.minor_support"),
                        Text(" to the relabeled tuple. The column equality identifies nonsingularity with independence of the "
                            + "actual endpoint columns, and rank six converts independence of six elements into the basis "
                            + "property."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("twelve-element-morales-bound"),
                DeclarationHandle.Create(Module + ".exists_twelve_element_rank_six_orientable"),
                H("A rank-six witness on twelve elements"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("There is a matroid M whose ground is the whole twelve-element endpoint type and whose rank is "
                            + "six. It admits a representation over the field of sixteen elements by columns with six "
                            + "coordinates, with independence matching on every subset of the ground as in "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.Represents"),
                        Text(".")),
                    Paragraph(Text("There is an integer-valued sign on endpoint lists. On six-tuples it takes values in {−1, 0, 1} "
                            + "and is nonzero somewhere. Swapping adjacent entries of a length-six list negates its sign. For "
                            + "every six-tuple, including one with repeated entries, the sign is nonzero exactly when the "
                            + "range is an M-basis.")),
                    Paragraph(Text("Given any ordered four-tuple, let p(y,z) be the sign after appending y, z. For every a, b, c, d "
                            + "the three products p(a,b)p(c,d), −p(a,c)p(b,d), and p(a,d)p(b,c) are all zero or contain both "
                            + "signs. This follows from "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesCertificate.three_term"),
                        Text(" and gives the chirotope axiom.")),
                    Paragraph(Text("For every field K and every K-module on an additive commutative group, any column "
                            + "representation of M in that module forces K to have characteristic two. The leg ranks recover a "
                            + "common tip direction and allow rescaling. The all-second basis and the four dependent "
                            + "transversals give the characteristic constraint of "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion.ringChar_eq_two"),
                        Text(".")),
                    Paragraph(Text("The construction keeps the endpoint columns of Santiago Morales, Orientable matroids "
                            + "representable only in characteristic p, Definition 2.7 and Section 3.1. Orientability uses "
                            + "Definition 2.2. The witness gives an upper bound of twelve in Question 5.1, on page 11 of "
                            + "arXiv:2612.14131v1 (https://arxiv.org/html/2612.14131v1#S5.Thmtheorem1)."))),
                DescribeRole.Theorem))));
}
