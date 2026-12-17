using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Representability;

internal sealed class MoralesRankThreeCoordinateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Representability/MoralesRankThreeCoordinate";
    private const string Bridge = "D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A normalized frame, fifteen intersection constraints and a nonzero column 18 determine the "
        + "nineteen columns up to nonzero scale. The additional dependence of columns 13, 15 and 18 "
        + "forces characteristic 103.",
        H("Projective coordinates forcing characteristic 103"),
        Blocks(
            Node("integerPoint", "The nineteen integer points",
                "The points are indexed from 0 through 18. Their coordinates are (1,0,0), (0,1,0), (0,0,1), "
                + "(1,1,1), (0,1,1), (1,1,0), (1,2,1), (2,2,1), (2,3,2), (1,2,2), (0,1,2), "
                + "(1,0,−1), (1,0,−3), (1,4,2), (13,22,16), (5,8,5), (10,13,5), (52,39,15), (52,15,15).",
                DescribeRole.Definition),
            Node("HasNormalizedFrame", "Four-point projective frame",
                "Each of the first four columns is a nonzero scalar multiple of its prescribed integer point cast into the field.",
                DescribeRole.Definition),
            Node("HasIntersections", "Incidence constraints",
                "At each step the determinants of the target column with each of the two prescribed earlier pairs vanish. "
                + "The determinant formed by either pair and the first column of the other pair is nonzero. "
                + "These conditions allow column 18 to be zero. Interpreting that column as a projective point "
                + "requires the separate hypothesis that it is nonzero.",
                DescribeRole.Definition),
            Node("forced_coordinates", "Incidences determine projective coordinates",
                "Over any field K, for a nineteen-column family in K³ satisfying the frame and all fifteen intersection "
                + "conditions, with column 18 nonzero, every column is a nonzero scalar multiple of its prescribed "
                + "point. Each earlier column occurs in one of the nonzero determinant premises, so it is nonzero. "
                + "Strong induction uses the cross product of the two line normals. The nonzero common point "
                + "forces the resulting scalar to be nonzero even in positive characteristic."),
            Node("exceptional_integer_det", "The exceptional determinant",
                "The determinant with ordered integer columns 13, 15, 18 is exactly 103."),
            Node("cast_103_eq_zero_of_normalized", "The exceptional dependence forces 103 to vanish",
                "For every field K, the normalized frame, the intersection conditions, nonzero column 18 and dependence "
                + "of columns 13, 15, 18 imply that the image of 103 in K is zero. Nonzero scalar factors cancel."),
            Describe.Lean(DescribeId.Create("candidate"), DeclarationHandle.Create(Module + ".candidate"),
                H("The reference column matroid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply "), Ref(Bridge + ".columnMatroid"),
                    Text(" to the nineteen prescribed integer points reduced in ZMod 103."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("normalized-representation"),
                DeclarationHandle.Create(Module + ".exists_normalized_representation"),
                H("Arbitrary representations give normalized coordinates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For every field K and every K-module on an additive "
                    + "commutative group, suppose the vector family represents the reference matroid in the sense of "),
                    Ref(Bridge + ".Represents"), Text(". Restrict to the span of the first three columns and use their basis "
                    + "coordinates. The fourth point has three nonzero coordinates, so an invertible diagonal map normalizes "
                    + "it. The resulting family in K³ has the normalized frame, every column is nonzero, and for every "
                    + "ordered triple its determinant is nonzero exactly when the reference determinant is nonzero."))),
                DescribeRole.Theorem),
            Node("cast_103_eq_zero_of_represents", "Every representation annihilates 103",
                "Every representation of the reference column matroid, over any field and in any vector space, forces "
                + "103 to be zero in that field. The normalized family inherits the fifteen incidences and the exceptional dependence."),
            Node("ringChar_eq_103_of_represents", "Characteristic of every representing field",
                "Since 103 is prime, every representation of the reference matroid over any field K in any K-module forces ringChar K = 103."),
            Node("ringChar_eq_103_of_same_independence", "Transfer by agreement on all independent subsets",
                "For any field K, any K-module on an additive commutative group and any nineteen-column family v, "
                + "if for every subset I of Fin 19 the reference columns are linearly independent on I exactly when "
                + "v is linearly independent on I, then ringChar K = 103."))));

    private static DocumentBlock Node(string name, string title, string prose, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
